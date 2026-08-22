use subtype_trans::ctx::Ctx;
use subtype_trans::with_big_stack;

fn usage() -> ! {
    eprintln!(
        "subtype-trans — an executable model of the Subtype.trans construction

  demos                          run all five hand-built demos
  demo <48|sandwich|handout|promote|birth>
  cgate [trials] [depth] [seeds]                  §33 contravariant gates
  consume [trials] [depth] [seeds]                §39 field-case consumption
  residue [trials] [depth] [seeds]   the composeFuel fall-through enumeration
  (any subcommand) --pre-step1       counterfactual: model as it was before step 1
  shapes [trials] [depth] [seeds] [stress]         §77 measure-shape scorer
  main [trials] [depth] [seeds] [stress]     default 300 4 1,2,3,5,7,11,13
  blocks [trials] [seeds] [depth]            default 600 1..20 2
  fg [trials] [seeds] [depth]                default 600 1..20 2
  probe <declsub|declderiv|bothfolded>
  validate [blocks_trials] [fg_trials] [main_trials]
  coverage [blocks_trials] [fg_trials] [main_trials] [depth_cap]
  reach [trials] [cap]           §23 Route-1 reachability invariants (main/main-stress)
  ce5 <validate|sanity>          the transitivity-truth prover (phase 1)
"
    );
    std::process::exit(2)
}

fn seeds_arg(a: Option<&String>, dflt: Vec<u64>) -> Vec<u64> {
    match a {
        None => dflt,
        Some(s) => s.split(',').map(|x| x.parse().expect("seed")).collect(),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    with_big_stack(move || run(args));
}

fn run(args: Vec<String>) {
    let mut c = Ctx::new();
    // ⚠ `--mbflip`: simulate the approved `Gen.asMutBorrowF?` edit. Off by
    // default so the model keeps mirroring the Lean that actually ships.
    if std::env::args().any(|a| a == "--pre-step1") {
        c.simulate_pre_step1_mutborrow = true;
        eprintln!("[--pre-step1] COUNTERFACTUAL: suppressing Gen.asMutBorrowF? (pre-step-1 model)");
    }
    // A trailing `pyrng` argument switches the generators to the bit-exact
    // CPython Mersenne Twister, so a run can be diffed against the Python model.
    if args.iter().any(|a| a == "pyrng") {
        c.use_pyrng = true;
    }
    let args: Vec<String> = args.into_iter().filter(|a| a != "pyrng").collect();
    match args[0].as_str() {
        "rngcheck" => {
            // Print the first draws of `random.Random(seed)` so they can be
            // diffed against CPython.
            let seed: u64 = args.get(1).map_or(1, |x| x.parse().unwrap());
            let mut r = subtype_trans::rng::Rng::py(seed);
            let mut out = Vec::new();
            for i in 0..40 {
                match i % 3 {
                    0 => out.push(format!("u{:.17}", r.unit())),
                    1 => out.push(format!("b{}", r.below(9))),
                    _ => out.push(format!("r{}", r.randint(1, 2))),
                }
            }
            println!("{}", out.join(" "));
        }
        "demos" => c.demos().unwrap(),
        "demo" => {
            let which = args.get(1).map(String::as_str).unwrap_or_else(|| usage());
            match which {
                "48" => {
                    c.demo_48(true).unwrap();
                }
                "sandwich" => {
                    c.demo_sandwich(true).unwrap();
                }
                "handout" => {
                    c.demo_handout(true).unwrap();
                }
                "promote" => {
                    c.demo_promote(true).unwrap();
                }
                "birth" => {
                    c.demo_birth(true).unwrap();
                }
                _ => usage(),
            }
        }
        "consume" => {
            let trials: usize = args.get(1).map_or(200, |x| x.parse().unwrap());
            let depth: i32 = args.get(2).map_or(3, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(3), vec![1, 2, 3, 5, 7, 11, 13]);
            c.main_consume(trials, depth, &seeds, false);
        }
        "residue" => {
            let trials: usize = args.get(1).map_or(200, |x| x.parse().unwrap());
            let depth: i32 = args.get(2).map_or(3, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(3), vec![1, 2, 3, 5, 7, 11, 13]);
            c.main_residue(trials, depth, &seeds);
        }
        "cgate" => {
            let trials: usize = args.get(1).map_or(200, |x| x.parse().unwrap());
            let depth: i32 = args.get(2).map_or(3, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(3), vec![1, 2, 3, 5, 7, 11, 13]);
            c.main_cgate(trials, depth, &seeds);
        }
        "shapes" => {
            let trials: usize = args.get(1).map_or(200, |x| x.parse().unwrap());
            let depth: i32 = args.get(2).map_or(3, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(3), vec![1, 2, 3, 5, 7, 11, 13]);
            let stress = args.get(4).map(String::as_str) == Some("stress");
            c.main_shapes(trials, depth, &seeds, stress);
        }
        "main" => {
            let trials: usize = args.get(1).map_or(300, |x| x.parse().unwrap());
            let depth: i32 = args.get(2).map_or(4, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(3), vec![1, 2, 3, 5, 7, 11, 13]);
            let stress = args.get(4).map(String::as_str) == Some("stress");
            let s = c.driver_main(trials, depth, &seeds, stress);
            c.report_main(&s);
        }
        "blocks" => {
            let trials: usize = args.get(1).map_or(600, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(2), (1..=20).collect());
            let depth: i32 = args.get(3).map_or(2, |x| x.parse().unwrap());
            let s = c.driver_blocks(trials, &seeds, depth);
            c.report_blocks(&s);
        }
        "fg" => {
            let trials: usize = args.get(1).map_or(600, |x| x.parse().unwrap());
            let seeds = seeds_arg(args.get(2), (1..=20).collect());
            let depth: i32 = args.get(3).map_or(2, |x| x.parse().unwrap());
            let s = c.driver_fg(trials, &seeds, depth);
            c.report_fg(&s);
        }
        "probe" => match args.get(1).map(String::as_str).unwrap_or_else(|| usage()) {
            "declsub" => {
                c.probe_declsub().unwrap();
            }
            "declderiv" => c.probe_declderiv().unwrap(),
            "bothfolded" => {
                c.probe_bothfolded().unwrap();
            }
            _ => usage(),
        },
        "validate" => {
            // The same budgets as the Python reference runs of §1.
            let b: usize = args.get(1).map_or(600, |x| x.parse().unwrap());
            let f: usize = args.get(2).map_or(600, |x| x.parse().unwrap());
            let m: usize = args.get(3).map_or(300, |x| x.parse().unwrap());
            let rep = subtype_trans::validate::validate(b, f, m).unwrap();
            println!();
            if rep.failures.is_empty() {
                println!("VALIDATE: all assertions pass");
            } else {
                println!("VALIDATE: {} FAILURES", rep.failures.len());
                for x in &rep.failures {
                    println!("  FAIL {x}");
                }
                std::process::exit(1);
            }
        }
        "coverage" => {
            let b: usize = args.get(1).map_or(2000, |x| x.parse().unwrap());
            let f: usize = args.get(2).map_or(2000, |x| x.parse().unwrap());
            let m: usize = args.get(3).map_or(20000, |x| x.parse().unwrap());
            let cap: u32 = args.get(4).map_or(40, |x| x.parse().unwrap());
            subtype_trans::coverage::coverage(b, f, m, cap);
        }
        "reach" => {
            let trials: usize = args.get(1).map_or(5000, |x| x.parse().unwrap());
            let cap: u32 = args.get(2).map_or(30, |x| x.parse().unwrap());
            subtype_trans::reach::reach(trials, cap);
        }
        "ce5" => match args.get(1).map(String::as_str).unwrap_or_else(|| usage()) {
            "validate" => {
                let n = subtype_trans::ce5::validate();
                if n != 0 {
                    std::process::exit(1);
                }
            }
            "sanity" => {
                if !subtype_trans::ce5::sanity() {
                    std::process::exit(1);
                }
            }
            "bench" => {
                let n: usize = args.get(2).map_or(300, |x| x.parse().unwrap());
                let t = std::time::Instant::now();
                let total = subtype_trans::ce5::harness::bench(n);
                let el = t.elapsed().as_secs_f64();
                println!(
                    "ce5 bench: {n} validate-runs in {el:.4}s  ({:.1} runs/s, failures {total})",
                    n as f64 / el
                );
            }
            "search" => {
                let which = args.get(2).map(String::as_str).unwrap_or("all");
                subtype_trans::ce5::bat_search::main(which);
            }
            "samplecheck" => {
                for seed in [1u64, 7, 40] {
                    for (n, k) in [(30usize, 8usize), (100, 50), (12, 4), (200, 110), (7, 7)] {
                        let mut r = subtype_trans::rng::Rng::py(seed);
                        let pop: Vec<usize> = (0..n).collect();
                        let s = r.sample(&pop, k);
                        let items: Vec<String> = s.iter().map(|x| x.to_string()).collect();
                        println!("seed={seed} n={n} k={k}: [{}]", items.join(", "));
                    }
                }
            }
            "growth" => {
                let which = args.get(2).map(String::as_str).unwrap_or("rec_box");
                subtype_trans::ce5::bat_growth::main(which);
            }
            "nonuniform" => subtype_trans::ce5::bat_nonuniform::main(),
            "sandwich" => subtype_trans::ce5::bat_sandwich::main(),
            "lifetimes" => subtype_trans::ce5::bat_lifetimes::main(),
            "scen2" => subtype_trans::ce5::bat_scen2::main(args.get(2).map(String::as_str).unwrap_or("all")),
            "random" => {
                let seed: u64 = args.get(2).map_or(0, |x| x.parse().unwrap());
                let ndecl: usize = args.get(3).map_or(40, |x| x.parse().unwrap());
                subtype_trans::ce5::bat_random::main(seed, ndecl);
            }
            "forgetattack" => {
                let seed: u64 = args.get(2).map_or(0, |x| x.parse().unwrap());
                let ndecl: usize = args.get(3).map_or(200, |x| x.parse().unwrap());
                subtype_trans::ce5::bat_forgetattack::main(seed, ndecl);
            }
            "deep" => {
                let ndecl: usize = args.get(2).map_or(500, |x| x.parse().unwrap());
                subtype_trans::ce5::deep::main(ndecl);
            }
            "two_decls" => {
                let seed: u64 = args.get(2).map_or(0, |x| x.parse().unwrap());
                let nctx: usize = args.get(3).map_or(60, |x| x.parse().unwrap());
                let fref = args.iter().any(|a| a == "--force-ref");
                subtype_trans::ce5::bat_two_decls::main(seed, nctx, fref);
            }
            _ => usage(),
        },
        _ => usage(),
    }
}
