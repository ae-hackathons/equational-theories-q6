import Std

/- Equational Theories Project, Section 14, question 6.
   One binary operation, four identities. Std only, Lean 4.15.0. -/
namespace Q6
open scoped Classical
noncomputable section
variable {T : Type}

def Inj (f : T → T) := ∀ ⦃x y⦄, f x = f y → x = y
def Onto (f : T → T) := ∀ y, ∃ x, f x = y

def A (op : T → T → T) (x : T) := op x (op x x)
def B (op : T → T → T) (x : T) := op (op x x) x
def C (op : T → T → T) (x : T) := op x (A op x)

structure Laws (op : T → T → T) : Prop where
  diagonal : ∀ x y, op x x = op y y
  double : ∀ x, B op (A op x) = A op (A op (B op x))
  even : ∀ x, C op (A op (A op x)) = A op (A op (C op x))
  recover : ∀ x, op (C op (A op (B op x))) (A op (C op (B op x))) = x

/- Elementary finiteness tools. Exhaustive lists may have repeats. -/
theorem escape (f : Nat → T) (hf : ∀ i j, f i = f j → i = j)
    (l : List T) : ∃ i, f i ∉ l := by
  suffices ∀ n, ∃ i, n ≤ i ∧ f i ∉ l by
    obtain ⟨i,_,h⟩ := this 0
    exact ⟨i,h⟩
  induction l with
  | nil => intro n; exact ⟨n, Nat.le_refl n, by simp⟩
  | cons a l ih =>
    intro n
    obtain ⟨i,hi,fi⟩ := ih n
    by_cases e : f i = a
    · obtain ⟨j,hj,fj⟩ := ih (i+1)
      have ne : f j ≠ a := fun h => by have := hf j i (h.trans e.symm); omega
      exact ⟨j,by omega,by simp [ne,fj]⟩
    · exact ⟨i,hi,by simp [e,fi]⟩

def rep (f : T → T) : Nat → T → T
  | 0, x => x
  | n+1, x => f (rep f n x)

theorem rep_inj {f : T → T} (h : Inj f) (n : Nat) : Inj (rep f n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ _ ih => exact fun _ _ e => ih (h e)

theorem rep_add (f : T → T) (n m : Nat) (x : T) :
    rep f (n+m) x = rep f m (rep f n x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,rep,ih]; rfl

theorem rep_mul (f : T → T) (n m : Nat) (x : T) :
    rep f (n*m) x = rep (rep f n) m x := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.mul_succ,rep_add,ih]; rfl

theorem period (l : List T) (full : ∀ x, x ∈ l) (f : T → T) (h : Inj f) (x : T) :
    ∃ n, 0 < n ∧ rep f n x = x := by
  apply Classical.byContradiction; intro no
  have strict (i j : Nat) (lt : i < j) (e : rep f i x = rep f j x) : False := by
    have eq : rep f (j-i) x = x := by
      apply rep_inj h i
      rw [← rep_add, Nat.sub_add_cancel (by omega), e]
    exact no ⟨j-i,by omega,eq⟩
  have hj (i j : Nat) (e : rep f i x = rep f j x) : i = j := by
    by_cases h1 : i < j
    · exact False.elim (strict i j h1 e)
    by_cases h2 : j < i
    · exact False.elim (strict j i h2 e.symm)
    omega
  obtain ⟨i,hi⟩ := escape (fun n => rep f n x) hj l
  exact hi (full _)

theorem common (l : List T) (full : ∀ x, x ∈ l) (f : T → T) (h : Inj f) (s : List T) :
    ∃ n, 0 < n ∧ ∀ x ∈ s, rep f n x = x := by
  induction s with
  | nil => exact ⟨1,by decide, by simp⟩
  | cons a s ih =>
    obtain ⟨n,hn,fix⟩ := ih
    obtain ⟨m,hm,hit⟩ := period l full (rep f n) (rep_inj h n) a
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    intro x hx
    rw [rep_mul]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hit
    · have hs := fix x hx
      suffices ∀ k, rep (rep f n) k x = x from this m
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [rep, ih, hs]

theorem commute_rep (f g : T → T) (h : ∀ x, g (f x) = f (g x)) (n : Nat) (x : T) :
    g (rep f n x) = rep f n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,h,ih,rep]

theorem finite_trivial {op : T → T → T} (h : Laws op)
    (l : List T) (full : ∀ x, x ∈ l) (x y : T) : x = y := by
  have bi : Inj (B op) := by
    intro r s e
    rw [← h.recover r, ← h.recover s, e]
  obtain ⟨n,hn,fix⟩ := common l full (B op) bi l
  have dbl (k : Nat) (z : T) :
      rep (B op) (k+1) (A op z) =
      rep (fun t => A op (A op t)) (2^k) (rep (B op) (k+1) z) := by
    have aux (m : Nat) (t : T) :
        rep (B op) m (A op t) = rep (A op) (2^m) (rep (B op) m t) := by
      induction m generalizing t with
      | zero => rfl
      | succ m ih =>
        rw [show m+1 = 1+m by omega, rep_add, show rep (B op) 1 (A op t) =
          A op (A op (B op t)) from h.double _, ih, ih, ← rep_add, Nat.add_comm 1 m,
          Nat.pow_succ, Nat.mul_two]
        rw [Nat.add_comm m 1, rep_add (B op) 1 m]
        rfl
    rw [aux, Nat.pow_succ, Nat.mul_comm, rep_mul]
    rfl
  cases n with
  | zero => omega
  | succ k =>
    have same (z : T) : A op z = rep (fun t => A op (A op t)) (2^k) z := by
      have e := dbl k z
      rw [fix _ (full _),fix _ (full _)] at e
      exact e
    have comm (z : T) : C op (A op z) = A op (C op z) := by
      rw [same z, same (C op z)]
      exact commute_rep _ _ h.even _ _
    rw [← h.recover x, ← h.recover y, comm, comm (B op y)]
    exact h.diagonal _ _

/- Permutations of the integer grid. We use the left regular action,
   so distinct permutations disagree at every nonzero input. -/
abbrev Grid := Int × Int
structure P where
  f : Grid → Grid
  r : Grid → Grid
  left : ∀ x, r (f x) = x
  right : ∀ x, f (r x) = x

theorem P.ext {p q : P} (h : ∀ v, p.f v = q.f v) : p = q := by
  have e : p.r = q.r := by
    funext v
    exact (congrArg p.r ((q.right v).symm.trans (h (q.r v)).symm)).trans (p.left _)
  have d := funext h
  cases p; cases q; simp_all

def unit : P := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def inv (p : P) : P := ⟨p.r,p.f,p.right,p.left⟩
def prod (p q : P) : P :=
  ⟨fun x => p.f (q.f x), fun x => q.r (p.r x),
   fun x => by dsimp; rw [p.left,q.left], fun x => by dsimp; rw [q.right,p.right]⟩
infixr:72 " •ₚ " => prod
theorem assoc (p q s : P) : (p •ₚ q) •ₚ s = p •ₚ q •ₚ s := P.ext fun _ => rfl
theorem cancel {p q s : P} (e : p •ₚ s = q •ₚ s) : p = q := by
  apply P.ext; intro z
  have t : p.f (s.f (s.r z)) = q.f (s.f (s.r z)) :=
    congrArg (fun u : P => u.f (s.r z)) e
  rwa [s.right] at t

def shift (n : Int) : P :=
  ⟨fun z => (z.1+n,z.2), fun z => (z.1-n,z.2),
   by intro z; simp, by intro z; simp⟩
def a := shift 1
def b : P := ⟨fun z => (2*z.1+z.2%2,z.2/2), fun z => (z.1/2,2*z.2+z.1%2),
  by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> omega,
  by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> omega⟩
def c : P := ⟨fun z => (z.1,z.2+z.1%2), fun z => (z.1,z.2-z.1%2),
  by intro z; simp, by intro z; simp⟩
def u := c •ₚ a •ₚ b
def v := a •ₚ c •ₚ b
def j := v •ₚ inv u
def d := inv u

theorem ba : b •ₚ a = a •ₚ a •ₚ b := by
  apply P.ext; rintro ⟨x,y⟩
  apply Prod.ext <;> dsimp [prod,a,shift,b] <;> omega
theorem caa : c •ₚ a •ₚ a = a •ₚ a •ₚ c := by
  apply P.ext; rintro ⟨x,y⟩
  apply Prod.ext <;> dsimp [prod,a,shift,c] <;> omega

theorem a_ne : a ≠ unit := fun h => by
  have e := congrArg (fun p : P => p.f (0,0)) h
  revert e; decide
theorem j_ne : j ≠ unit := fun h => by
  have e := congrArg (fun p : P => p.f (1,0)) h
  revert e; decide
theorem j_na : j ≠ a := fun h => by
  have e := congrArg (fun p : P => p.f (1,0)) h
  revert e; decide

abbrev M := Option P
def act (p : P) : M → M := Option.map (prod p)
@[simp] theorem act_some (p x : P) : act p (some x) = some (p •ₚ x) := rfl
@[simp] theorem act_zero (p : P) : act p none = none := rfl
@[simp] theorem act_unit (x : M) : act unit x = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (P.ext fun _ => rfl)
theorem act_mul (p q : P) (x : M) : act (p •ₚ q) x = act p (act q x) := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (assoc p q x)
@[simp] theorem act_inv (p : P) (x : M) : act (inv p) (act p x) = x := by
  rw [← act_mul, show inv p •ₚ p = unit from P.ext p.left, act_unit]
@[simp] theorem inv_act (p : P) (x : M) : act p (act (inv p) x) = x := by
  rw [← act_mul, show p •ₚ inv p = unit from P.ext p.right, act_unit]
theorem free {p q : P} {x : M} (nz : x ≠ none) :
    act p x = act q x ↔ p = q := by
  cases x with
  | none => contradiction
  | some t => exact ⟨fun h => cancel (Option.some.inj h),fun h => by rw [h]⟩

def star (x y : M) : M :=
  if y = none then act a x else
  if x = none then act b y else
  if y = act a x then act c x else
  if y = act j x then act d x else none

theorem diag (x : M) : star x x = none := by
  by_cases h : x = none
  · simp [h,star]
  have n (p : P) (ne : p ≠ unit) : x ≠ act p x :=
    fun e => ne ((free h).mp (e.symm.trans (act_unit x).symm))
  simp [star,h,n a a_ne,n j j_ne]
theorem evalA (x : M) : A star x = act a x := by rw [A,diag]; simp [star]
theorem evalB (x : M) : B star x = act b x := by rw [B,diag]; cases x <;> simp [star]
theorem evalC (x : M) : C star x = act c x := by
  rw [C,evalA]; cases x <;> simp [star]
theorem model : Laws star where
  diagonal := by intros; rw [diag,diag]
  double := by intro x; rw [evalB,evalA,evalA,evalA,evalB,← act_mul,ba,act_mul,act_mul]
  even := by intro x; simp only [evalA,evalC,← act_mul,caa]
  recover := by
    intro x
    simp only [evalA,evalB,evalC,← act_mul]
    change star (act u x) (act v x) = x
    have e : act v x = act j (act u x) := by rw [j,act_mul,act_inv]
    have k : act d (act u x) = x := act_inv _ _
    cases x with
    | none => rfl
    | some t =>
      have hm : act u (some t) ≠ none := by simp
      have hn : act v (some t) ≠ none := by simp
      have neq : act v (some t) ≠ act a (act u (some t)) :=
        fun eq => j_na ((free hm).mp (e.symm.trans eq))
      rw [star, if_neg hn, if_neg hm, if_neg neq, if_pos e, k]

def points (n : Nat) : M := some (shift n)
theorem distinct (n m : Nat) (h : points n = points m) : n = m := by
  have e := congrArg (fun p : P => (p.f (0,0)).1) (Option.some.inj h)
  dsimp [shift] at e; omega
theorem infinite (l : List M) : ∃ x, x ∉ l := by
  obtain ⟨n,h⟩ := escape points distinct l
  exact ⟨_,h⟩
