/-
  Tests of the concrete syntax of BC crates (`BorrowCheck.BC.Syntax`): the
  printer `#bc_print` and its round trip through the elaborator, some error
  messages of the elaborator, and the delaborators of BC types.
-/
import BorrowCheck.BC.Syntax.Delab

namespace RoundTripTests

/-! ### A crate exercising every construct -/

crate X begin
  enum List<+T: Forget + Call> has Move if T: Move {
    Nil,
    Cons(T, Box<List<T>>),
  }

  struct Pair<+'a, =T: Forget + Call>(&'a T, u32) where 'a <= 'a has Move if T: Move, has Copy if T: Copy;

  struct Named<-'a> { x: &'a mut u32, y: bool }

  struct Unit has Move;

  enum Void {}

  enum Shape {
    Circle { r: u32 },
    Rect(u32, u32),
    Mixed { a: bool, u8 },
    Empty,
  }

  struct Attrs<=A, +B>(A, B) where B: Forget has Copy if A: Copy;

  enum Opt<+'a, -'b, =A: Forget, +B: Call> where 'b <= 'a, 'a <= 'b, A: Call, B: Forget has Move if A: Move { None, Some(&'a A, &'b B) }

  struct Ints(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool);

  struct Fresh<+'x0> {
    f: for<'y> fn(&'y u32, &'x0 u32),
    g: (for<'x, 'y> fn(&'x u32, &'y mut u32) -> &'x u32 where 'y <= 'x),
    h: for<'x> fn(&'x u32, (for<'y> fn(&'y u32, &'x u32) where 'x <= 'y)) -> (u32,),
    k: fn() -> fn(u32) -> (),
    t: ((), (u32,), (u32, bool)),
  }

  fn new<T>() -> List<T> {
    @out = List::<T>::Nil;
    return;
  }

  fn f<'a, 'b, T: Copy>(x: &'a mut T, y: &'b u32) -> u32 where 'b <= 'a {
    let z: u32;
    let w: (u32, bool);
    let p: for<'x> fn(&'x u32) -> u32;

    z = copy *y;
    w = (copy z, true);
    z = move w.0 + 1u32;
    if w.1 { nop; } else { abort; }
    if w.1 { nop; }
    switch z { 0u32 => { return; }, 1u32 => { nop; } _ => { abort; } }
    p = for<'x> g::<'x>;
    z = (copy p)::<'b>(copy y);
    z = g::<'b>(copy y);
    loop { break; }
    @out = move z;
    return;
  }

  fn g<'a>(x: &'a u32) -> u32 {
    @out = copy *x;
    return;
  }

  fn h<T>(l: List<T>) {
    match l { List::Nil => { nop; } List::Cons => { free (l as List::Cons).1; } }
    @out = ();
    return;
  }

  fn k<T: Move, U>(x: T, y: U) where T: Copy {
    @out = ();
    return;
  }

  fn mk<'a>() -> (fn(&'a u32) -> u32) where 'a <= 'a {
    @out = g::<'a>;
    return;
  }

  fn mk2<'a, 'b>() -> fn(&'a u32) -> u32 where 'b <= 'a {
    @out = g::<'a>;
    return;
  }

  fn mk3<'a>() -> (fn() where 'a <= 'a) where 'a <= 'a {
    nop;
  }

  fn ops<'a>(r: &'a u32, b: Box<List<u32>>, s: (List<u32>, Box<Box<Shape>>), q: fn(u32) -> u32) -> i32 {
    let a: u32;
    let c: bool;
    let i: i32;
    let n: i8;
    let l: List<u32>;
    let pr: Pair<'a, u32>;
    let pp: &'a mut Pair<'a, u32>;
    let u: Unit;
    let sh: Shape;
    let t: ();
    let t1: (u8,);
    let f0: fn(&'a u32) -> u32;

    a = copy *r;
    a = copy a - 1u32;
    a = copy a * 2u32;
    a = copy a / 2u32;
    a = copy a % 2u32;
    c = copy a < 1u32;
    c = copy a <= 1u32;
    c = copy a > 1u32;
    c = copy a >= 1u32;
    c = copy a == 1u32;
    c = copy a != 1u32;
    a = copy a & 1u32;
    a = copy a | 1u32;
    a = copy a ^ 1u32;
    a = copy a << 1u32;
    a = copy a >> 1u32;
    c = !copy c;
    i = -(-3i32);
    i = copy a as i32;
    n = (-128i8);
    b = Box::new(List::<u32>::Cons(3u32, move b));
    l = List::<u32>::Cons(0u32, move b);
    pr = Pair::<u32>(copy r, 0u32);
    pp = &mut pr;
    pp = &two_phase pr;
    r = &(*pp as Pair).1;
    r = & *r;
    r = &*pp.1;
    u = Unit;
    sh = Shape::Circle(1u32);
    sh = Shape::Rect(1u32, 2u32);
    sh = Shape::Empty;
    t = ();
    t1 = (1u8,);
    f0 = g::<'a>;
    l = new::<u32>();
    a = (copy q)(copy a);
    @out = k::<u32, bool>(copy a, true);
    match *b { List::Nil => { nop; } List::Cons => { nop; } }
    match s.0 { List::Cons => { nop; } }
    match **s.1 { Shape::Circle => { nop; } Shape::Empty => { abort; } }
    match t { }
    switch i { (-1i32) => { nop; } 0i32 => { } }
    switch c { true => { nop; } }
    switch c { false => { nop; } true => { abort; } }
    loop {
      loop { break 1; }
      continue;
      continue 1;
    }
    return;
  }
end

/--
info: enum List<+T: Forget + Call> has Move if T: Move {
  Nil,
  Cons(T, Box<List<T>>),
}

struct Pair<+'a, =T: Forget + Call>(&'a T, u32) where 'a <= 'a has Move if T: Move, has Copy if T: Copy;

struct Named<-'a> {
  x: &'a mut u32,
  y: bool,
}

struct Unit has Move;

enum Void { }

enum Shape {
  Circle { r: u32 },
  Rect(u32, u32),
  Mixed { a: bool, u8 },
  Empty,
}

struct Attrs<=A, +B: Forget>(A, B) has Copy if A: Copy;

enum Opt<+'a, -'b, =A: Forget + Call, +B: Forget + Call> where 'b <= 'a, 'a <= 'b has Move if A: Move {
  None,
  Some(&'a A, &'b B),
}

struct Ints(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool);

struct Fresh<+'x0> {
  f: for<'x1> fn(&'x1 u32, &'x0 u32),
  g: (for<'x1, 'x2> fn(&'x1 u32, &'x2 mut u32) -> &'x1 u32 where 'x2 <= 'x1),
  h: for<'x1> fn(&'x1 u32, (for<'x2> fn(&'x2 u32, &'x1 u32) where 'x1 <= 'x2)) -> (u32,),
  k: fn() -> fn(u32),
  t: ((), (u32,), (u32, bool)),
}

fn new<T>() -> List<T> {
  @out = List::<T>::Nil;
  return;
}

fn f<'a, 'b, T: Copy>(x: &'a mut T, y: &'b u32) -> u32 where 'b <= 'a {
  let z: u32;
  let w: (u32, bool);
  let p: for<'x0> fn(&'x0 u32) -> u32;

  z = copy *y;
  w = (copy z, true);
  z = move w.0 + 1u32;
  if w.1 { nop; } else { abort; }
  if w.1 { nop; }
  switch z {
    0u32 => { return; }
    1u32 => { nop; }
    _ => { abort; }
  }
  p = for<'x0> g::<'x0>;
  z = (copy p)::<'b>(copy y);
  z = g::<'b>(copy y);
  loop { break; }
  @out = move z;
  return;
}

fn g<'a>(x: &'a u32) -> u32 {
  @out = copy *x;
  return;
}

fn h<T>(l: List<T>) {
  match l {
    List::Nil => { nop; }
    List::Cons => { free (l as List::Cons).1; }
  }
  @out = ();
  return;
}

fn k<T: Move + Copy, U>(x: T, y: U) {
  @out = ();
  return;
}

fn mk<'a>() -> fn(&'a u32) -> u32 where 'a <= 'a {
  @out = g::<'a>;
  return;
}

fn mk2<'a, 'b>() -> fn(&'a u32) -> u32 where 'b <= 'a {
  @out = g::<'a>;
  return;
}

fn mk3<'a>() -> (fn() where 'a <= 'a) where 'a <= 'a {
  nop;
}

fn ops<'a>(r: &'a u32, b: Box<List<u32>>, s: (List<u32>, Box<Box<Shape>>), q: fn(u32) -> u32) -> i32 {
  let a: u32;
  let c: bool;
  let i: i32;
  let n: i8;
  let l: List<u32>;
  let pr: Pair<'a, u32>;
  let pp: &'a mut Pair<'a, u32>;
  let u: Unit;
  let sh: Shape;
  let t: ();
  let t1: (u8,);
  let f0: fn(&'a u32) -> u32;

  a = copy *r;
  a = copy a - 1u32;
  a = copy a * 2u32;
  a = copy a / 2u32;
  a = copy a % 2u32;
  c = copy a < 1u32;
  c = copy a <= 1u32;
  c = copy a > 1u32;
  c = copy a >= 1u32;
  c = copy a == 1u32;
  c = copy a != 1u32;
  a = copy a & 1u32;
  a = copy a | 1u32;
  a = copy a ^ 1u32;
  a = copy a << 1u32;
  a = copy a >> 1u32;
  c = !copy c;
  i = -(-3i32);
  i = copy a as i32;
  n = (-128i8);
  b = Box::new(List::<u32>::Cons(3u32, move b));
  l = List::<u32>::Cons(0u32, move b);
  pr = Pair::<u32>(copy r, 0u32);
  pp = &mut pr;
  pp = &two_phase pr;
  r = &(*pp as Pair).1;
  r = & *r;
  r = & *pp.1;
  u = Unit;
  sh = Shape::Circle(1u32);
  sh = Shape::Rect(1u32, 2u32);
  sh = Shape::Empty;
  t = ();
  t1 = (1u8,);
  f0 = g::<'a>;
  l = new::<u32>();
  a = (copy q)(copy a);
  @out = k::<u32, bool>(copy a, true);
  match *b {
    List::Nil => { nop; }
    List::Cons => { nop; }
  }
  match s.0 {
    List::Cons => { nop; }
  }
  match **s.1 {
    Shape::Circle => { nop; }
    Shape::Empty => { abort; }
  }
  match t { }
  switch i {
    (-1i32) => { nop; }
    0i32 => { }
  }
  switch c {
    true => { nop; }
  }
  switch c {
    false => { nop; }
    true => { abort; }
  }
  loop {
    loop { break 1; }
    continue;
    continue 1;
  }
  return;
}
-/
#guard_msgs in #bc_print X

/-! The printed crate, pasted back. -/

crate Y begin
  enum List<+T: Forget + Call> has Move if T: Move {
    Nil,
    Cons(T, Box<List<T>>),
  }

  struct Pair<+'a, =T: Forget + Call>(&'a T, u32) where 'a <= 'a has Move if T: Move, has Copy if T: Copy;

  struct Named<-'a> {
    x: &'a mut u32,
    y: bool,
  }

  struct Unit has Move;

  enum Void { }

  enum Shape {
    Circle { r: u32 },
    Rect(u32, u32),
    Mixed { a: bool, u8 },
    Empty,
  }

  struct Attrs<=A, +B: Forget>(A, B) has Copy if A: Copy;

  enum Opt<+'a, -'b, =A: Forget + Call, +B: Forget + Call> where 'b <= 'a, 'a <= 'b has Move if A: Move {
    None,
    Some(&'a A, &'b B),
  }

  struct Ints(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool);

  struct Fresh<+'x0> {
    f: for<'x1> fn(&'x1 u32, &'x0 u32),
    g: (for<'x1, 'x2> fn(&'x1 u32, &'x2 mut u32) -> &'x1 u32 where 'x2 <= 'x1),
    h: for<'x1> fn(&'x1 u32, (for<'x2> fn(&'x2 u32, &'x1 u32) where 'x1 <= 'x2)) -> (u32,),
    k: fn() -> fn(u32),
    t: ((), (u32,), (u32, bool)),
  }

  fn new<T>() -> List<T> {
    @out = List::<T>::Nil;
    return;
  }

  fn f<'a, 'b, T: Copy>(x: &'a mut T, y: &'b u32) -> u32 where 'b <= 'a {
    let z: u32;
    let w: (u32, bool);
    let p: for<'x0> fn(&'x0 u32) -> u32;

    z = copy *y;
    w = (copy z, true);
    z = move w.0 + 1u32;
    if w.1 { nop; } else { abort; }
    if w.1 { nop; }
    switch z {
      0u32 => { return; }
      1u32 => { nop; }
      _ => { abort; }
    }
    p = for<'x0> g::<'x0>;
    z = (copy p)::<'b>(copy y);
    z = g::<'b>(copy y);
    loop { break; }
    @out = move z;
    return;
  }

  fn g<'a>(x: &'a u32) -> u32 {
    @out = copy *x;
    return;
  }

  fn h<T>(l: List<T>) {
    match l {
      List::Nil => { nop; }
      List::Cons => { free (l as List::Cons).1; }
    }
    @out = ();
    return;
  }

  fn k<T: Move + Copy, U>(x: T, y: U) {
    @out = ();
    return;
  }

  fn mk<'a>() -> fn(&'a u32) -> u32 where 'a <= 'a {
    @out = g::<'a>;
    return;
  }

  fn mk2<'a, 'b>() -> fn(&'a u32) -> u32 where 'b <= 'a {
    @out = g::<'a>;
    return;
  }

  fn mk3<'a>() -> (fn() where 'a <= 'a) where 'a <= 'a {
    nop;
  }

  fn ops<'a>(r: &'a u32, b: Box<List<u32>>, s: (List<u32>, Box<Box<Shape>>), q: fn(u32) -> u32) -> i32 {
    let a: u32;
    let c: bool;
    let i: i32;
    let n: i8;
    let l: List<u32>;
    let pr: Pair<'a, u32>;
    let pp: &'a mut Pair<'a, u32>;
    let u: Unit;
    let sh: Shape;
    let t: ();
    let t1: (u8,);
    let f0: fn(&'a u32) -> u32;

    a = copy *r;
    a = copy a - 1u32;
    a = copy a * 2u32;
    a = copy a / 2u32;
    a = copy a % 2u32;
    c = copy a < 1u32;
    c = copy a <= 1u32;
    c = copy a > 1u32;
    c = copy a >= 1u32;
    c = copy a == 1u32;
    c = copy a != 1u32;
    a = copy a & 1u32;
    a = copy a | 1u32;
    a = copy a ^ 1u32;
    a = copy a << 1u32;
    a = copy a >> 1u32;
    c = !copy c;
    i = -(-3i32);
    i = copy a as i32;
    n = (-128i8);
    b = Box::new(List::<u32>::Cons(3u32, move b));
    l = List::<u32>::Cons(0u32, move b);
    pr = Pair::<u32>(copy r, 0u32);
    pp = &mut pr;
    pp = &two_phase pr;
    r = &(*pp as Pair).1;
    r = & *r;
    r = & *pp.1;
    u = Unit;
    sh = Shape::Circle(1u32);
    sh = Shape::Rect(1u32, 2u32);
    sh = Shape::Empty;
    t = ();
    t1 = (1u8,);
    f0 = g::<'a>;
    l = new::<u32>();
    a = (copy q)(copy a);
    @out = k::<u32, bool>(copy a, true);
    match *b {
      List::Nil => { nop; }
      List::Cons => { nop; }
    }
    match s.0 {
      List::Cons => { nop; }
    }
    match **s.1 {
      Shape::Circle => { nop; }
      Shape::Empty => { abort; }
    }
    match t { }
    switch i {
      (-1i32) => { nop; }
      0i32 => { }
    }
    switch c {
      true => { nop; }
    }
    switch c {
      false => { nop; }
      true => { abort; }
    }
    loop {
      loop { break 1; }
      continue;
      continue 1;
    }
    return;
  }
end

example : X.Ty.List = Y.Ty.List := rfl
example : X.Ty.Pair = Y.Ty.Pair := rfl
example : X.Ty.Named = Y.Ty.Named := rfl
example : X.Ty.Unit = Y.Ty.Unit := rfl
example : X.Ty.Void = Y.Ty.Void := rfl
example : X.Ty.Shape = Y.Ty.Shape := rfl
example : X.Ty.Attrs = Y.Ty.Attrs := rfl
example : X.Ty.Opt = Y.Ty.Opt := rfl
example : X.Ty.Ints = Y.Ty.Ints := rfl
example : X.Ty.Fresh = Y.Ty.Fresh := rfl
example : X.Fn.new = Y.Fn.new := rfl
example : X.Fn.f = Y.Fn.f := rfl
example : X.Fn.g = Y.Fn.g := rfl
example : X.Fn.h = Y.Fn.h := rfl
example : X.Fn.k = Y.Fn.k := rfl
example : X.Fn.mk = Y.Fn.mk := rfl
example : X.Fn.mk2 = Y.Fn.mk2 := rfl
example : X.Fn.mk3 = Y.Fn.mk3 := rfl
example : X.Fn.ops = Y.Fn.ops := rfl
example : X.decls = Y.decls := rfl

/-! Printing is idempotent. -/

/--
info: enum List<+T: Forget + Call> has Move if T: Move {
  Nil,
  Cons(T, Box<List<T>>),
}

struct Pair<+'a, =T: Forget + Call>(&'a T, u32) where 'a <= 'a has Move if T: Move, has Copy if T: Copy;

struct Named<-'a> {
  x: &'a mut u32,
  y: bool,
}

struct Unit has Move;

enum Void { }

enum Shape {
  Circle { r: u32 },
  Rect(u32, u32),
  Mixed { a: bool, u8 },
  Empty,
}

struct Attrs<=A, +B: Forget>(A, B) has Copy if A: Copy;

enum Opt<+'a, -'b, =A: Forget + Call, +B: Forget + Call> where 'b <= 'a, 'a <= 'b has Move if A: Move {
  None,
  Some(&'a A, &'b B),
}

struct Ints(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool);

struct Fresh<+'x0> {
  f: for<'x1> fn(&'x1 u32, &'x0 u32),
  g: (for<'x1, 'x2> fn(&'x1 u32, &'x2 mut u32) -> &'x1 u32 where 'x2 <= 'x1),
  h: for<'x1> fn(&'x1 u32, (for<'x2> fn(&'x2 u32, &'x1 u32) where 'x1 <= 'x2)) -> (u32,),
  k: fn() -> fn(u32),
  t: ((), (u32,), (u32, bool)),
}

fn new<T>() -> List<T> {
  @out = List::<T>::Nil;
  return;
}

fn f<'a, 'b, T: Copy>(x: &'a mut T, y: &'b u32) -> u32 where 'b <= 'a {
  let z: u32;
  let w: (u32, bool);
  let p: for<'x0> fn(&'x0 u32) -> u32;

  z = copy *y;
  w = (copy z, true);
  z = move w.0 + 1u32;
  if w.1 { nop; } else { abort; }
  if w.1 { nop; }
  switch z {
    0u32 => { return; }
    1u32 => { nop; }
    _ => { abort; }
  }
  p = for<'x0> g::<'x0>;
  z = (copy p)::<'b>(copy y);
  z = g::<'b>(copy y);
  loop { break; }
  @out = move z;
  return;
}

fn g<'a>(x: &'a u32) -> u32 {
  @out = copy *x;
  return;
}

fn h<T>(l: List<T>) {
  match l {
    List::Nil => { nop; }
    List::Cons => { free (l as List::Cons).1; }
  }
  @out = ();
  return;
}

fn k<T: Move + Copy, U>(x: T, y: U) {
  @out = ();
  return;
}

fn mk<'a>() -> fn(&'a u32) -> u32 where 'a <= 'a {
  @out = g::<'a>;
  return;
}

fn mk2<'a, 'b>() -> fn(&'a u32) -> u32 where 'b <= 'a {
  @out = g::<'a>;
  return;
}

fn mk3<'a>() -> (fn() where 'a <= 'a) where 'a <= 'a {
  nop;
}

fn ops<'a>(r: &'a u32, b: Box<List<u32>>, s: (List<u32>, Box<Box<Shape>>), q: fn(u32) -> u32) -> i32 {
  let a: u32;
  let c: bool;
  let i: i32;
  let n: i8;
  let l: List<u32>;
  let pr: Pair<'a, u32>;
  let pp: &'a mut Pair<'a, u32>;
  let u: Unit;
  let sh: Shape;
  let t: ();
  let t1: (u8,);
  let f0: fn(&'a u32) -> u32;

  a = copy *r;
  a = copy a - 1u32;
  a = copy a * 2u32;
  a = copy a / 2u32;
  a = copy a % 2u32;
  c = copy a < 1u32;
  c = copy a <= 1u32;
  c = copy a > 1u32;
  c = copy a >= 1u32;
  c = copy a == 1u32;
  c = copy a != 1u32;
  a = copy a & 1u32;
  a = copy a | 1u32;
  a = copy a ^ 1u32;
  a = copy a << 1u32;
  a = copy a >> 1u32;
  c = !copy c;
  i = -(-3i32);
  i = copy a as i32;
  n = (-128i8);
  b = Box::new(List::<u32>::Cons(3u32, move b));
  l = List::<u32>::Cons(0u32, move b);
  pr = Pair::<u32>(copy r, 0u32);
  pp = &mut pr;
  pp = &two_phase pr;
  r = &(*pp as Pair).1;
  r = & *r;
  r = & *pp.1;
  u = Unit;
  sh = Shape::Circle(1u32);
  sh = Shape::Rect(1u32, 2u32);
  sh = Shape::Empty;
  t = ();
  t1 = (1u8,);
  f0 = g::<'a>;
  l = new::<u32>();
  a = (copy q)(copy a);
  @out = k::<u32, bool>(copy a, true);
  match *b {
    List::Nil => { nop; }
    List::Cons => { nop; }
  }
  match s.0 {
    List::Cons => { nop; }
  }
  match **s.1 {
    Shape::Circle => { nop; }
    Shape::Empty => { abort; }
  }
  match t { }
  switch i {
    (-1i32) => { nop; }
    0i32 => { }
  }
  switch c {
    true => { nop; }
  }
  switch c {
    false => { nop; }
    true => { abort; }
  }
  loop {
    loop { break 1; }
    continue;
    continue 1;
  }
  return;
}
-/
#guard_msgs in #bc_print Y

/-! ### External declarations -/

crate Ext begin
  external fn ext_f<T>(x: T) -> T;

  external type Vec<+T>;

  fn user(v: Vec<u32>) { @out = ext_f::<Vec<u32>>(move v); return; }
end

/--
info: external type Vec<+T>;

external fn ext_f<T>(x: T) -> T;

fn user(v: Vec<u32>) {
  @out = ext_f::<Vec<u32>>(move v);
  return;
}
-/
#guard_msgs in #bc_print Ext

crate Ext2 begin
  external type Vec<+T>;

  external fn ext_f<T>(x: T) -> T;

  fn user(v: Vec<u32>) {
    @out = ext_f::<Vec<u32>>(move v);
    return;
  }
end

/-- The externals of `Ext`, as externals of `Ext2`. -/
def toExt2 (e : Ext.Externals) : Ext2.Externals :=
  ⟨e.«Vec.constructors», e.«ext_f.locals», e.«ext_f.body»⟩

example (e : Ext.Externals) : Ext.Ty.Vec e = Ext2.Ty.Vec (toExt2 e) := rfl
example (e : Ext.Externals) : Ext.Fn.ext_f e = Ext2.Fn.ext_f (toExt2 e) := rfl
example : Ext.Fn.user = Ext2.Fn.user := rfl
example (e : Ext.Externals) : Ext.decls e = Ext2.decls (toExt2 e) := rfl

/-! ### Errors of the printer -/

/-- error: 'Nope' is not a crate (no 'Nope.decls') -/
#guard_msgs in #bc_print Nope

/-! ### BC types that are not Rust types

Mutable borrows whose promised and current types differ, loans, bottoms and the
empty lifetime (as they appear in environments, e.g. in hints). -/
crate B begin
  struct T<+'a>(&'a mut (bool | u32), mut_loan 'a u32, shared_loan ∅ bool, ⊥(u32), &∅ u8);

  fn f<'a, T>(x: T) {
    let y: mut_loan 'a Box<u32>;

    return;
  }

  fn g<'a>() {
    let b: Box<u32>;

    @out = f::<'a, mut_loan 'a Box<u32>>(move b);
    return;
  }
end

open BorrowCheck.BC in
example : (B.Ty.T.ctor 0).types =
    [.mutBorrow (some (.free ⟨"a"⟩)) (.lit .bool) (.lit (.int .u32)),
     .mutLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32)),
     .shrLoan none (.lit .bool), .bot (.lit (.int .u32)), .shrBorrow none (.lit (.int .u8))] := rfl

/--
info: struct T<+'a>(&'a mut (bool | u32), mut_loan 'a u32, shared_loan ∅ bool, ⊥(u32), &∅ u8);

fn f<'a, T>(x: T) {
  let y: mut_loan 'a Box<u32>;

  return;
}

fn g<'a>() {
  let b: Box<u32>;

  @out = f::<'a, mut_loan 'a Box<u32>>(move b);
  return;
}
-/
#guard_msgs in #bc_print B

/-- error: the empty lifetime `∅` cannot be passed as an argument -/
#guard_msgs in
crate E13 begin
  fn f<'a>() { return; }

  fn g() { @out = f::<∅>(); return; }
end

/-! ### Errors of the elaborator -/

/-- error: the constructor has 1 fields -/
#guard_msgs in
crate EF1 begin
  enum L<+T> { N(T) }

  fn f(x: L<u32>) -> u32 { @out = copy (x as L::N).1; return; }
end

/-- error: 'L' is not a struct: expected 'L::C' -/
#guard_msgs in
crate EF3 begin
  enum L<+T> { N(T) }

  fn f(x: L<u32>) -> u32 { @out = copy (x as L).0; return; }
end

/-- error: 'L' has no constructor 'M' -/
#guard_msgs in
crate EF2 begin
  enum L<+T> { N(T) }

  fn f(x: L<u32>) -> u32 { @out = copy (x as L::M).0; return; }
end


/-- error: unknown type 'Foo' -/
#guard_msgs in
crate E1 begin
  fn f(x: Foo) { return; }
end

/-- error: 'L': explicit generic arguments `::<…>` are required -/
#guard_msgs in
crate E2 begin
  enum L<+T> { N }

  fn f() -> L<u32> { @out = L::N; return; }
end

/-- error: 'L' takes 0 lifetime and 1 type arguments -/
#guard_msgs in
crate E3 begin
  enum L<+T> { N }

  fn f(x: L<u32, u32>) { return; }
end

/-- error: duplicate switch arm '0u32' -/
#guard_msgs in
crate E4 begin
  fn f(x: u32) { switch x { 0u32 => { } 0u32 => { nop; } } }
end

/-- error: duplicate match arm 'A' -/
#guard_msgs in
crate E5 begin
  enum L { A, B }

  fn f(x: L) { match x { L::A => { } L::B => { } L::A => { } } }
end

/-- error: undeclared lifetime 'a -/
#guard_msgs in
crate E6 begin
  fn f(x: &'a u32) { return; }
end

/-- error: undeclared lifetime 'b -/
#guard_msgs in
crate E7 begin
  struct S<+'a> { x: &'b u32 }
end

/-- error: unknown variable 'yy' -/
#guard_msgs in
crate E8 begin
  fn f(x: u32) { @out = move yy; return; }
end

/-- error: unknown variable 'true' -/
#guard_msgs in
crate E9 begin
  fn f() { if true { nop; } return; }
end

/-- error: 'S' is also a type -/
#guard_msgs in
crate E10 begin
  struct S(u32);

  fn S(x: u32) { return; }
end

/-- error: 'u32' is a reserved type name -/
#guard_msgs in
crate E11 begin
  fn f<u32>(x: u32) { return; }
end

/-- error: duplicate variable 'x' -/
#guard_msgs in
crate E12 begin
  fn f(x: u32) { let x: bool; return; }
end

/-! Clauses are explicit: without bounds or attributes, there are none. -/
crate C begin
  struct S<+T>(T);

  fn f<T>(x: T) { @out = (); return; }
end

example : C.Ty.S.move = none ∧ C.Ty.S.copy = none ∧ C.Ty.S.forget = [] ∧
    C.Ty.S.call = [] := ⟨rfl, rfl, rfl, rfl⟩
example : C.Fn.f.move = [] ∧ C.Fn.f.copy = [] ∧ C.Fn.f.forget = [] :=
  ⟨rfl, rfl, rfl⟩

/-- error: a type parameter cannot have a `Move` bound -/
#guard_msgs in
crate E14 begin
  struct S<+T: Move>(T);
end

/-- error: a function type parameter cannot have a `Call` bound -/
#guard_msgs in
crate E15 begin
  fn f<T: Call>(x: T) { return; }
end

/-- error: duplicate bound `T: Forget` -/
#guard_msgs in
crate E16 begin
  fn f<T: Forget>(x: T) where T: Forget { return; }
end

/-- error: 'U' is not a type parameter -/
#guard_msgs in
crate E17 begin
  fn f<T>(x: T) where U: Forget { return; }
end

/-- error: the conditions of `has Move` are `Move` bounds -/
#guard_msgs in
crate E18 begin
  struct S<+T>(T) has Move if T: Copy;
end

/-- error: duplicate `has Copy` clause -/
#guard_msgs in
crate E19 begin
  struct S<+T>(T) has Copy if T: Copy, has Copy;
end

/-! Constructors take no lifetime arguments. -/
/-- error: 'P' takes 0 lifetime and 1 type arguments -/
#guard_msgs in
crate E20 begin
  struct P<+'a, +T: Forget + Call>(&'a T) has Move;

  fn f<'a>(x: &'a u32) -> P<'a, &'a u32> { @out = P::<'a, &'a u32>(copy x); return; }
end

/-- error: 'I' takes no generic arguments -/
#guard_msgs in
crate E21 begin
  struct I<='a>(u32) has Move;

  fn f<'a>() -> I<'a> { @out = I::<'a>(0u32); return; }
end

/-! The keywords of `has` clauses are not reserved: `and` is still an identifier. -/
crate H begin
  struct S<+T, +U>(T, U) has Move if T: Move and U: Move;

  fn f(and: u32) { @out = (); return; }
end

example : H.Ty.S.move = some [true, true] := rfl

/-! The clauses list the type parameters in parameter order. -/
crate K begin
  struct S<+T, +U, +V: Forget + Call>(T, U, V) has Move if U: Move and T: Move;

  fn f<T: Copy + Forget, U: Move + Forget>(x: T, y: U) { @out = (); return; }
end

example : K.Ty.S.move = some [true, true, false] ∧ K.Ty.S.forget = ["V"] ∧ K.Ty.S.call = ["V"] :=
  ⟨rfl, rfl, rfl⟩
example : K.Fn.f.move = ["U"] ∧ K.Fn.f.copy = ["T"] ∧ K.Fn.f.forget = ["T", "U"] :=
  ⟨rfl, rfl, rfl⟩

/-! `assert_abort!(p);` is the `switch` aborting unless `p` holds, and is printed
back as such. -/
crate A begin
  fn f(b: bool) {
    assert_abort!(b);
    return;
  }
end

example : A.Fn.f.body =
    [.switch ⟨"b", []⟩
      (BorrowCheck.BC.PartialMap.ofList [(.bool true, []), (.bool false, [.abort])]) none, .return] := rfl

/--
info: fn f(b: bool) {
  assert_abort!(b);
  return;
}
-/
#guard_msgs in
#bc_print A

/-! A function's `where` clause is never captured by a function-pointer return
type: the constraint `'b <= 'a` belongs to `fp`. -/
crate W begin
  fn fp<'a, 'b>() -> fn(&'a u32) -> u32 where 'b <= 'a { abort; }
end

example : W.Fn.fp.lifetimeConstraints = [⟨⟨"b"⟩, ⟨"a"⟩⟩] := rfl

example : W.Fn.fp.output =
    .fnPtr 0 [] [.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))] (.lit (.int .u32)) := rfl

end RoundTripTests

/-! ### Delaborators

Without a crate, the constructors are displayed by their index; with the crate
`pp.bc.crate` (set by the display of the goals of the tactics), by their name. -/

/-- info: List<u32> : BorrowCheck.BC.Value -/
#guard_msgs in #check (BorrowCheck.BC.Value.adt "List" [] [.lit (.int .u32)])

/-- info: Pair<'a, T> : BorrowCheck.BC.Value -/
#guard_msgs in #check (BorrowCheck.BC.Value.adt "Pair" [some (.free ⟨"a"⟩)] [.var "T"])

/-- info: List::#1<u32>(u32, Box (List<u32>)) : BorrowCheck.BC.Value -/
#guard_msgs in
#check (BorrowCheck.BC.Value.cons "List" 1 [.lit (.int .u32)]
  [.lit (.int .u32), .box (.adt "List" [] [.lit (.int .u32)])])

/-- info: List::Cons<u32>(u32, Box (List<u32>)) : BorrowCheck.BC.Value -/
#guard_msgs in
set_option pp.bc.crate "RoundTripTests.X.decls" in
#check (BorrowCheck.BC.Value.cons "List" 1 [.lit (.int .u32)]
  [.lit (.int .u32), .box (.adt "List" [] [.lit (.int .u32)])])

/-- info: Pair::#0<u32>(bool) : BorrowCheck.BC.Value -/
#guard_msgs in #check (BorrowCheck.BC.Value.cons "Pair" 0 [.lit (.int .u32)] [.lit .bool])

/-- info: Pair<u32>(bool) : BorrowCheck.BC.Value -/
#guard_msgs in
set_option pp.bc.crate "RoundTripTests.X.decls" in
#check (BorrowCheck.BC.Value.cons "Pair" 0 [.lit (.int .u32)] [.lit .bool])

/-- info: Unknown::#2(T) : BorrowCheck.BC.Value -/
#guard_msgs in #check (BorrowCheck.BC.Value.cons "Unknown" 2 [] [.var "T"])

/-- info: () : BorrowCheck.BC.Value -/
#guard_msgs in #check (BorrowCheck.BC.Value.tuple [])

/-- info: (bool,) : BorrowCheck.BC.Value -/
#guard_msgs in #check (BorrowCheck.BC.Value.tuple [.lit .bool])

/-- info: for<1> fn(&⟨0, 0⟩ u32) -> () where ⟨0, 0⟩ <= 'a : BorrowCheck.BC.Value -/
#guard_msgs in
#check (BorrowCheck.BC.Value.fnPtr 1 [⟨some (.bound ⟨0, 0⟩), some (.free ⟨"a"⟩)⟩]
  [.shrBorrow (some (.bound ⟨0, 0⟩)) (.lit (.int .u32))] (.tuple []))

/-- info: fun τ => (τ, List<τ>) : BorrowCheck.BC.Value → BorrowCheck.BC.Value -/
#guard_msgs in
#check fun (τ : BorrowCheck.BC.Value) => BorrowCheck.BC.Value.tuple [τ, .adt "List" [] [τ]]

/-- info: BorrowCheck.BC.Value.adt "List" [] [u32] : BorrowCheck.BC.Value -/
#guard_msgs in
set_option pp.bc.syntax false in
#check (BorrowCheck.BC.Value.adt "List" [] [.lit (.int .u32)])
