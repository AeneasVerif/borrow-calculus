//! Random number generation.
//!
//! Two generators:
//!
//! * [`Rng::new`] — a deterministic 64-bit xorshift*, written here so the crate
//!   has no dependencies and runs are reproducible across machines.  This is
//!   the default for all drivers.
//! * [`Rng::py`] — a **bit-exact port of CPython's `random.Random`**
//!   (MT19937 + `random()` + `_randbelow_with_getrandbits`), so the Rust and
//!   Python models can be driven by *identical draws* and their outputs
//!   compared exactly.  This is the faithfulness check; see
//!   `reports/report-rust-model-agent.md` §5.

const N: usize = 624;
const M: usize = 397;
const MATRIX_A: u32 = 0x9908_b0df;
const UPPER_MASK: u32 = 0x8000_0000;
const LOWER_MASK: u32 = 0x7fff_ffff;

struct Mt {
    mt: [u32; N],
    mti: usize,
}

impl Mt {
    fn init_genrand(s: u32) -> Mt {
        let mut mt = [0u32; N];
        mt[0] = s;
        for i in 1..N {
            mt[i] = 1812433253u32
                .wrapping_mul(mt[i - 1] ^ (mt[i - 1] >> 30))
                .wrapping_add(i as u32);
        }
        Mt { mt, mti: N }
    }

    /// `init_by_array`, exactly as `_randommodule.c`.  CPython seeds an integer
    /// `n` by taking `abs(n)` split into little-endian 32-bit words, so a seed
    /// in `1..=0xffffffff` gives the one-word key `[n]`.
    fn seed(key: &[u32]) -> Mt {
        let mut r = Mt::init_genrand(19650218);
        let (mut i, mut j) = (1usize, 0usize);
        let mut k = N.max(key.len());
        while k > 0 {
            r.mt[i] = (r.mt[i] ^ (r.mt[i - 1] ^ (r.mt[i - 1] >> 30)).wrapping_mul(1664525))
                .wrapping_add(key[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= N {
                r.mt[0] = r.mt[N - 1];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
            k -= 1;
        }
        let mut k = N - 1;
        while k > 0 {
            r.mt[i] = (r.mt[i] ^ (r.mt[i - 1] ^ (r.mt[i - 1] >> 30)).wrapping_mul(1566083941))
                .wrapping_sub(i as u32);
            i += 1;
            if i >= N {
                r.mt[0] = r.mt[N - 1];
                i = 1;
            }
            k -= 1;
        }
        r.mt[0] = 0x8000_0000;
        r.mti = N;
        r
    }

    fn genrand_u32(&mut self) -> u32 {
        if self.mti >= N {
            let mag01 = [0u32, MATRIX_A];
            for kk in 0..N - M {
                let y = (self.mt[kk] & UPPER_MASK) | (self.mt[kk + 1] & LOWER_MASK);
                self.mt[kk] = self.mt[kk + M] ^ (y >> 1) ^ mag01[(y & 1) as usize];
            }
            for kk in N - M..N - 1 {
                let y = (self.mt[kk] & UPPER_MASK) | (self.mt[kk + 1] & LOWER_MASK);
                self.mt[kk] = self.mt[kk + M - N] ^ (y >> 1) ^ mag01[(y & 1) as usize];
            }
            let y = (self.mt[N - 1] & UPPER_MASK) | (self.mt[0] & LOWER_MASK);
            self.mt[N - 1] = self.mt[M - 1] ^ (y >> 1) ^ mag01[(y & 1) as usize];
            self.mti = 0;
        }
        let mut y = self.mt[self.mti];
        self.mti += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^= y >> 18;
        y
    }

    /// `getrandbits(k)` for `0 < k <= 32`.
    fn getrandbits(&mut self, k: u32) -> u32 {
        self.genrand_u32() >> (32 - k)
    }

    /// `Random._randbelow_with_getrandbits`.
    fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            return 0;
        }
        // `n.bit_length()`
        let k = usize::BITS - n.leading_zeros();
        loop {
            let r = self.getrandbits(k) as usize;
            if r < n {
                return r;
            }
        }
    }

    /// `Random.random()` — `genrand_res53`.
    fn unit(&mut self) -> f64 {
        let a = self.genrand_u32() >> 5;
        let b = self.genrand_u32() >> 6;
        (a as f64 * 67108864.0 + b as f64) * (1.0 / 9007199254740992.0)
    }
}

enum Kind {
    Xor(u64),
    Py(Box<Mt>),
}

pub struct Rng {
    kind: Kind,
}

impl Rng {
    /// The default generator: 64-bit xorshift*, splitmix-seeded.
    pub fn new(seed: u64) -> Self {
        let mut z = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        Rng {
            kind: Kind::Xor(if z == 0 { 0x9E37_79B9_7F4A_7C15 } else { z }),
        }
    }

    /// A bit-exact `random.Random(seed)` for a non-negative integer seed.
    pub fn py(seed: u64) -> Self {
        let key: Vec<u32> = if seed == 0 {
            vec![0]
        } else {
            let mut k = Vec::new();
            let mut n = seed;
            while n > 0 {
                k.push((n & 0xffff_ffff) as u32);
                n >>= 32;
            }
            k
        };
        Rng {
            kind: Kind::Py(Box::new(Mt::seed(&key))),
        }
    }

    #[inline]
    fn xor_next(s: &mut u64) -> u64 {
        let mut x = *s;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        *s = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// Uniform in `0..n` — `random.Random._randbelow(n)`.
    #[inline]
    pub fn below(&mut self, n: usize) -> usize {
        match &mut self.kind {
            Kind::Xor(s) => ((Rng::xor_next(s) >> 11) as usize) % n,
            Kind::Py(m) => m.below(n),
        }
    }

    /// `random.Random.random()`: uniform in `[0, 1)`.
    #[inline]
    pub fn unit(&mut self) -> f64 {
        match &mut self.kind {
            Kind::Xor(s) => (Rng::xor_next(s) >> 11) as f64 * (1.0 / (1u64 << 53) as f64),
            Kind::Py(m) => m.unit(),
        }
    }

    /// `random.Random.randint(a, b)`, inclusive on both ends.
    #[inline]
    pub fn randint(&mut self, a: usize, b: usize) -> usize {
        a + self.below(b - a + 1)
    }

    /// `random.Random.choice(seq)`.
    #[inline]
    pub fn choice<'a, T>(&mut self, seq: &'a [T]) -> &'a T {
        &seq[self.below(seq.len())]
    }

    /// `random.Random.sample(population, k)` — a bit-exact port of CPython's
    /// `Lib/random.py::sample`, both the small-`n` pool branch and the large-`n`
    /// selected-set branch (chosen by the same `setsize` heuristic).  Uses
    /// `_randbelow` (`below`), already validated against CPython.
    pub fn sample<T: Clone>(&mut self, population: &[T], k: usize) -> Vec<T> {
        let n = population.len();
        let mut setsize = 21usize;
        if k > 5 {
            // `setsize += 4 ** ceil(log(k*3, 4))`
            let e = ((k as f64 * 3.0).ln() / 4f64.ln()).ceil();
            setsize += 4f64.powf(e) as usize;
        }
        let mut result: Vec<T> = Vec::with_capacity(k);
        if n <= setsize {
            let mut pool: Vec<T> = population.to_vec();
            for i in 0..k {
                let j = self.below(n - i);
                result.push(pool[j].clone());
                pool[j] = pool[n - i - 1].clone();
            }
        } else {
            let mut selected: std::collections::HashSet<usize> = std::collections::HashSet::new();
            for _ in 0..k {
                let mut j = self.below(n);
                while selected.contains(&j) {
                    j = self.below(n);
                }
                selected.insert(j);
                result.push(population[j].clone());
            }
        }
        result
    }
}
