import Surjunctive

/- Two binary identities, with ordinary universally quantified parameters.
   F = BA, T = AB. Recovery uses (F T T) and (T F T). -/
namespace Q6
namespace Pair
open scoped Classical
noncomputable section
variable {X : Type}

def A' (op : X → X → X) (z x : X) := op x (op z z)
def B' (op : X → X → X) (y x : X) := op (op y y) x
def T (op : X → X → X) (y z x : X) := A' op z (B' op y x)
def F (op : X → X → X) (y z x : X) := B' op y (A' op z x)
structure Laws2 (op : X → X → X) : Prop where
  power : ∀ y z x, T op y z (T op y z x) = F op y z (F op y z (F op y z x))
  recover : ∀ y z x, op (F op y z (T op y z (T op y z x)))
                        (T op y z (F op y z (T op y z x))) = x

theorem onto_aux (l : List X) (full : ∀ x, x ∈ l) (f : X → X) (i : Inj f) : Onto f := by
  intro x
  obtain ⟨n,hn,e⟩ := period l full f i x
  cases n with
  | zero => omega
  | succ m => exact ⟨rep f m x,e⟩

theorem odd_period (t f b : X → X) (bi : Inj b)
    (bt : ∀ x, b (t x) = f (b x))
    (p : ∀ x, t (t x) = f (f (f x)))
    (n : Nat) (hn : 0 < n) (fix : ∀ x, rep t n x = x) :
    ∃ m, ∀ x, rep t (2*m+1) x = x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 1
    · exact ⟨n/2,by rw [show 2*(n/2)+1 = n by omega]; exact fix⟩
    let m := n/2
    have nn : 2*m = n := by unfold m; omega
    apply ih m (by omega) (by omega)
    have h (q : Nat) (x : X) : rep f (3*q) x = rep t (2*q) x := by
      rw [rep_mul,rep_mul,show rep f 3 = rep t 2 from funext (fun w => (p w).symm)]
    have conj (q : Nat) (x : X) : b (rep t q x) = rep f q (b x) := by
      induction q with
      | zero => rfl
      | succ q j => rw [rep,bt,j,rep]
    intro x
    have e : rep t (3*m) x = x := by
      apply bi
      rw [conj,h,nn,fix]
    rwa [show 3*m = n+m by omega,rep_add,fix] at e

theorem comm (l : List X) (full : ∀ x, x ∈ l)
    (t f b : X → X) (ti : Inj t) (bi : Inj b)
    (bt : ∀ x, b (t x) = f (b x)) (p : ∀ x, t (t x) = f (f (f x))) :
    ∀ x, f (t x) = t (f x) := by
  obtain ⟨n,hn,fix⟩ := common l full t ti l
  obtain ⟨m,h⟩ := odd_period t f b bi bt p n hn (fun x => fix x (full x))
  have e (x : X) : rep (rep t 2) (m+1) x = t x := by
    rw [← rep_mul,show 2*(m+1) = (2*m+1)+1 by omega,rep,h]
  have c (x : X) : f (rep t 2 x) = rep t 2 (f x) := by
    change f (t (t x)) = t (t (f x))
    rw [p,p (f x)]
  intro x
  rw [← e x,commute_rep _ _ c,e]

theorem collapse {op : X → X → X} (h : Laws2 op)
    (l : List X) (full : ∀ x, x ∈ l) (u v : X) : u = v := by
  have ti (y z : X) : Inj (T op y z) := by
    intro a b e
    rw [← h.recover y z a,← h.recover y z b,e]
  have bi (y : X) : Inj (B' op y) :=
    fun _ _ e => ti y u (congrArg (A' op u) e)
  have bo (y : X) := onto_aux l full _ (bi y)
  have ai (z : X) : Inj (A' op z) := by
    intro a b
    obtain ⟨i,rfl⟩ := bo u a
    obtain ⟨j,rfl⟩ := bo u b
    exact fun e => congrArg (B' op u) (ti u z e)
  have ao (z : X) := onto_aux l full _ (ai z)
  have recov (y z x : X) :
      op (F op y z (T op y z (T op y z x))) (F op y z (T op y z (T op y z x))) = x := by
    have e := h.recover y z x
    have c := comm l full _ _ _ (ti y z) (bi y) (fun _ => rfl) (h.power y z)
    rwa [← c] at e
  have reach (x : X) : ∃ z, op z z = x := ⟨_,recov u u x⟩
  have diag' (x : X) : op x x = x := by
    obtain ⟨w,hw⟩ := reach x
    obtain ⟨r,hr⟩ := bo w x
    obtain ⟨s,hs⟩ := ao w x
    obtain ⟨z,hz⟩ := reach r
    obtain ⟨y,hy⟩ := reach s
    have ea : A' op z x = x := by unfold A'; rw [hz,← hw]; exact hr.trans hw.symm
    have eb : B' op y x = x := by unfold B'; rw [hy,← hw]; exact hs.trans hw.symm
    simpa only [T,F,ea,eb] using recov y z x
  have same (y z x : X) : F op y z x = x := by
    let t := T op y z
    let f := F op y z
    have p (a : X) : t (t a) = f (f (f a)) := h.power y z a
    have four (a : X) : f (f (f (f a))) = a := by
      have e := recov y z a
      rw [diag',h.power] at e
      exact e
    have ft (a : X) : f (B' op y a) = B' op y (t a) := rfl
    have t4 (a : X) : t (t (t (t a))) = a := by
      apply bi y
      rw [← ft,← ft,← ft,← ft,four]
    have two (a : X) : f (f a) = a := by
      have e := t4 a
      rwa [p,p a,four] at e
    have tt (a : X) : t (t a) = a := by
      apply bi y
      rw [← ft,← ft,two]
    exact (two (f x)).symm.trans ((p x).symm.trans (tt x))
  have const (x : X) : A' op u x = A' op v x :=
    bi u ((same u u x).trans (same u v x).symm)
  have e := const u
  unfold A' at e
  rw [diag',diag' v] at e
  apply bi u
  unfold B'
  rw [diag']
  exact e

/- A t^2 = t^3 A on the integer grid. -/
def alpha : P :=
  ⟨fun w => (3*(w.1/2) + (2*w.2 + w.1%2)%3, (2*w.2 + w.1%2)/3),
   fun w => (2*(w.1/3) + (3*w.2 + w.1%3)%2, (3*w.2 + w.1%3)/2),
   by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> omega,
   by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> omega⟩
def tau := shift 1
def beta := inv alpha •ₚ tau
def phi := beta •ₚ alpha
def leftWord := phi •ₚ tau •ₚ tau
def rightWord := tau •ₚ phi •ₚ tau
def link := rightWord •ₚ inv leftWord
def undo := inv leftWord

theorem grid : alpha •ₚ tau •ₚ tau = tau •ₚ tau •ₚ tau •ₚ alpha := by
  apply P.ext; rintro ⟨x,y⟩
  apply Prod.ext <;> dsimp [prod,alpha,tau,shift] <;> omega
theorem alphaBeta : alpha •ₚ beta = tau :=
  P.ext fun x => alpha.right (tau.f x)
theorem powers : tau •ₚ tau = phi •ₚ phi •ₚ phi := by
  have z : alpha •ₚ phi = tau •ₚ alpha := by rw [phi,← assoc,alphaBeta]
  have e : alpha •ₚ tau •ₚ tau = alpha •ₚ phi •ₚ phi •ₚ phi := by
    rw [grid,← assoc alpha phi,z,assoc,← assoc alpha phi,z,assoc,z]
  apply P.ext; intro w
  have e' := congrArg (fun p : P => alpha.r (p.f w)) e
  change alpha.r (alpha.f ((tau •ₚ tau).f w)) =
         alpha.r (alpha.f ((phi •ₚ phi •ₚ phi).f w)) at e'
  rwa [alpha.left,alpha.left] at e'

theorem link_ne : link ≠ unit := fun h => by
  have e := congrArg (fun p : P => p.f (leftWord.f (0,0))) h
  revert e; decide

def op2 (x y : M) : M :=
  if y = none then act alpha x else
  if x = none then act beta y else
  if y = act link x then act undo x else none

theorem diag2 (x : M) : op2 x x = none := by
  by_cases h : x = none
  · simp [op2,h]
  have neq : x ≠ act link x :=
    fun e => link_ne ((free h).mp (e.symm.trans (act_unit x).symm))
  simp [op2,h,neq]

theorem model2 : Laws2 op2 := by
  have ea (z x : M) : A' op2 z x = act alpha x := by rw [A',diag2]; simp [op2]
  have eb (y x : M) : B' op2 y x = act beta x := by rw [B',diag2]; cases x <;> simp [op2]
  have et (y z x : M) : T op2 y z x = act tau x := by rw [T,ea,eb,← act_mul,alphaBeta]
  have ef (y z x : M) : F op2 y z x = act phi x := by rw [F,eb,ea,← act_mul,phi]
  constructor
  · intro y z x
    rw [et,et,ef,ef,ef,← act_mul,powers,act_mul,act_mul]
  · intro y z x
    simp only [et,ef,← act_mul]
    change op2 (act leftWord x) (act rightWord x) = x
    have e : act rightWord x = act link (act leftWord x) := by
      rw [link,act_mul,act_inv]
    have k : act undo (act leftWord x) = x := act_inv _ _
    cases x with
    | none => rfl
    | some t =>
      have hm : act leftWord (some t) ≠ none := by simp
      have hn : act rightWord (some t) ≠ none := by simp
      rw [op2, if_neg hn, if_neg hm, if_pos e, k]

/- First-order syntax for op2, including all point parameters. -/
variable {I : Type}
abbrev Env (I : Type) := I → M

def push (x : M) (ρ : Env I) : Env (Option I)
  | none => x
  | some i => ρ i

inductive Term (I : Type) where
  | var : I → Term I
  | par : M → Term I
  | mul : Term I → Term I → Term I

def Term.val : Term I → Env I → M
  | .var i, ρ => ρ i
  | .par x, _ => x
  | .mul s t, ρ => op2 (s.val ρ) (t.val ρ)

inductive Formula : Type → Type 1 where
  | eq : {J : Type} → Term J → Term J → Formula J
  | neg : {J : Type} → Formula J → Formula J
  | both : {J : Type} → Formula J → Formula J → Formula J
  | ex : {J : Type} → Formula (Option J) → Formula J

def Formula.holds : {J : Type} → Formula J → Env J → Prop
  | _, .eq t u, ρ => t.val ρ = u.val ρ
  | _, .neg f, ρ => ¬f.holds ρ
  | _, .both f g, ρ => f.holds ρ ∧ g.holds ρ
  | _, .ex f, ρ => ∃ x, f.holds (push x ρ)

inductive Word (I : Type) where
  | pt : M → Word I
  | mv : P → I → Word I

def val : Word I → Env I → M
  | .pt x, _ => x
  | .mv p i, ρ => act p (ρ i)

def move (p : P) : Word I → Word I
  | .pt x => .pt (act p x)
  | .mv q i => .mv (p •ₚ q) i
@[simp] theorem val_move (p : P) (w : Word I) (ρ : Env I) :
    val (move p w) ρ = act p (val w ρ) := by cases w <;> simp [move,val,act_mul]

inductive Simple : (Env I → Prop) → Prop where
  | truth (p : Prop) : Simple (fun _ => p)
  | eq (s t : Word I) : Simple (fun ρ => val s ρ = val t ρ)
  | neg {f} : Simple f → Simple (fun ρ => ¬f ρ)
  | both {f g} : Simple f → Simple g → Simple (fun ρ => f ρ ∧ g ρ)

variable {f g : Env I → Prop}
theorem Simple.change (h : Simple f) (e : ∀ ρ, f ρ ↔ g ρ) : Simple g :=
  (show f = g from funext (fun ρ => propext (e ρ))) ▸ h

theorem Simple.either (h : Simple f) (k : Simple g) :
    Simple (fun ρ => f ρ ∨ g ρ) :=
  (h.neg.both k.neg).neg.change (by intro ρ; by_cases hf : f ρ <;> simp [hf])

theorem branch (s t : Word I) (h : Simple f) (k : Simple g) :
    Simple (fun ρ => if val s ρ = val t ρ then f ρ else g ρ) := by
  have b := Simple.eq s t
  apply ((b.both h).either (b.neg.both k)).change
  intro ρ
  by_cases e : val s ρ = val t ρ <;> simp [e]

theorem term_cases (t : Term I) (R : M → Env I → Prop)
    (h : ∀ w : Word I, Simple (fun ρ => R (val w ρ) ρ)) :
    Simple (fun ρ => R (t.val ρ) ρ) := by
  induction t generalizing R with
  | par x => exact h (.pt x)
  | var i => simpa [val,Term.val] using h (.mv unit i)
  | mul s t ih jh =>
    apply ih (fun x ρ => R (op2 x (t.val ρ)) ρ)
    intro w
    apply jh (fun y ρ => R (op2 (val w ρ) y) ρ)
    intro z
    have aux := branch z (.pt none) (h (move alpha w))
      (branch w (.pt none) (h (move beta z))
        (branch z (move link w) (h (move undo w)) (h (.pt none))))
    apply aux.change
    intro ρ
    simp only [op2,val_move,show val (Word.pt none) ρ = none from rfl]
    by_cases e : val z ρ = none
    · simp [e]
    by_cases e' : val w ρ = none
    · simp [e,e']
    simp only [if_neg e, if_neg e']
    split <;> rfl

def replace (w : Word I) : Word (Option I) → Word I
  | .pt x => .pt x
  | .mv p none => move p w
  | .mv p (some i) => .mv p i

theorem val_replace (w : Word I) (z : Word (Option I)) (ρ : Env I) :
    val (replace w z) ρ = val z (push (val w ρ) ρ) := by
  match z with
  | .pt _ => rfl
  | .mv _ none => exact val_move _ _ _
  | .mv _ (some _) => rfl

variable {F : Env (Option I) → Prop}
theorem Simple.subst (h : Simple F) (w : Word I) :
    Simple (fun ρ => F (push (val w ρ) ρ)) := by
  induction h with
  | truth p => exact .truth p
  | eq s t => simpa only [val_replace] using Simple.eq (replace w s) (replace w t)
  | neg _ ih => exact ih.neg
  | both _ _ ih jh => exact ih.both jh

def Avoid (x : M) (L : List (Word I)) (ρ : Env I) :=
  ∀ w ∈ L, x ≠ val w ρ

def Split (F : Env (Option I) → Prop) :=
  ∃ (L : List (Word I)) (g : Env I → Prop), Simple g ∧
    ∀ ρ x, Avoid x L ρ → (F (push x ρ) ↔ g ρ)

theorem sep (p : P) (w : Word I) (x : M) (ρ : Env I)
    (h : Avoid x [move (inv p) w] ρ) : act p x ≠ val w ρ := by
  intro e
  apply h _ (List.mem_singleton_self _)
  rw [val_move,← e,act_inv]

theorem split_eq (s t : Word (Option I)) :
    Split (fun ρ => val s ρ = val t ρ) := by
  match s,t with
  | .mv p none, .mv q none =>
    refine ⟨[.pt none],_,Simple.truth (p=q),fun ρ x h => ?_⟩
    exact free (x:=x) (h (.pt none) (by simp))
  | .mv p none, .pt z =>
    exact ⟨[move (inv p) (.pt z)],_,Simple.truth False,fun ρ x h =>
      iff_false_intro (sep p (.pt z) x ρ h)⟩
  | .mv p none, .mv q (some i) =>
    exact ⟨[move (inv p) (.mv q i)],_,Simple.truth False,fun ρ x h =>
      iff_false_intro (sep p (.mv q i) x ρ h)⟩
  | .pt z, .mv p none =>
    exact ⟨[move (inv p) (.pt z)],_,Simple.truth False,fun ρ x h =>
      iff_false_intro (Ne.symm (sep p (.pt z) x ρ h))⟩
  | .mv q (some i), .mv p none =>
    exact ⟨[move (inv p) (.mv q i)],_,Simple.truth False,fun ρ x h =>
      iff_false_intro (Ne.symm (sep p (.mv q i) x ρ h))⟩
  | .pt z, .pt r => exact ⟨[],_,Simple.truth (z=r),fun _ _ _ => Iff.rfl⟩
  | .pt z, .mv q (some i) =>
    exact ⟨[],_,Simple.eq (.pt z) (.mv q i),fun _ _ _ => Iff.rfl⟩
  | .mv q (some i), .pt z =>
    exact ⟨[],_,Simple.eq (.mv q i) (.pt z),fun _ _ _ => Iff.rfl⟩
  | .mv p (some i), .mv q (some k) =>
    exact ⟨[],_,Simple.eq (.mv p i) (.mv q k),fun _ _ _ => Iff.rfl⟩

theorem Simple.splitVar (h : Simple F) : Split F := by
  induction h with
  | truth p => exact ⟨[],_,.truth p,fun _ _ _ => Iff.rfl⟩
  | eq s t => exact split_eq s t
  | neg _ ih =>
    obtain ⟨L,_,hg,e⟩ := ih
    exact ⟨L,_,hg.neg,fun ρ x a' => not_congr (e ρ x a')⟩
  | both _ _ ih jh =>
    obtain ⟨L,_,hg,e⟩ := ih
    obtain ⟨K,_,hh,d'⟩ := jh
    exact ⟨L++K,_,hg.both hh, fun ρ x h => and_congr
      (e ρ x fun w hw => h w (List.mem_append_left _ hw))
      (d' ρ x fun w hw => h w (List.mem_append_right _ hw))⟩

theorem Simple.finiteOr (h : Simple F) (L : List (Word I)) :
    Simple (fun ρ => ∃ w ∈ L, F (push (val w ρ) ρ)) := by
  induction L with
  | nil => simpa using (Simple.truth (I:=I) False)
  | cons w ws ih =>
    apply ((h.subst w).either ih).change
    intro ρ
    simp

theorem Simple.project (h : Simple F) : Simple (fun ρ => ∃ x, F (push x ρ)) := by
  obtain ⟨L,_,hg,e⟩ := h.splitVar
  apply (hg.either (h.finiteOr L)).change
  intro ρ
  constructor
  · rintro (gen | ⟨w,_,hw⟩)
    · obtain ⟨x,hx⟩ := infinite (L.map (fun w => val w ρ))
      exact ⟨x,(e ρ x (fun w hw eq => hx (List.mem_map.mpr ⟨w,hw,eq.symm⟩))).mpr gen⟩
    · exact ⟨_,hw⟩
  · rintro ⟨x,hx⟩
    by_cases he : ∃ w ∈ L, x = val w ρ
    · obtain ⟨w,hw,rfl⟩ := he
      exact Or.inr ⟨w,hw,hx⟩
    · exact Or.inl ((e ρ x (fun w hw eq => he ⟨w,hw,eq⟩)).mp hx)

theorem eliminate (φ : Formula I) : Simple φ.holds := by
  induction φ with
  | eq s t =>
    apply term_cases s (fun x ρ => x = t.val ρ)
    intro w
    apply term_cases t (fun y ρ => val w ρ = y)
    intro z
    exact Simple.eq w z
  | neg _ ih => exact ih.neg
  | both _ _ ih jh => exact ih.both jh
  | ex _ ih => exact ih.project

abbrev One := Option Empty
abbrev Two := Option One
def emptyEnv : Env Empty := fun i => nomatch i
def one (x : M) := push x emptyEnv

def Definable (f : M → M) :=
  ∃ φ : Formula Two, ∀ x y, φ.holds (push y (one x)) ↔ f x = y

theorem unary {S : Env One → Prop} (h : Simple S) :
    ∃ L : List M, ∀ x y, x ∉ L → y ∉ L → (S (one x) ↔ S (one y)) := by
  obtain ⟨K,_,_,e⟩ := h.splitVar
  let L := K.map (fun w => val w emptyEnv)
  have good (x : M) (hx : x ∉ L) : Avoid x K emptyEnv :=
    fun w hw eq => hx (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  exact ⟨L,fun x y hx hy => (e _ x (good x hx)).trans (e _ y (good y hy)).symm⟩

theorem finite_cover (L : List (Word One)) (φ : Formula Two)
    (cover : ∀ x, ∃ w ∈ L, φ.holds (push (val w (one x)) (one x))) :
    ∃ (w : Word One) (K : List M), ∀ x, x ∉ K →
        φ.holds (push (val w (one x)) (one x)) := by
  suffices ∀ D : List M, (∀ x, x ∉ D → ∃ w ∈ L, φ.holds (push (val w (one x)) (one x))) →
      ∃ (w : Word One) (K : List M), ∀ x, x ∉ K →
        φ.holds (push (val w (one x)) (one x)) from this [] (fun x _ => cover x)
  clear cover
  induction L with
  | nil =>
    intro D h
    obtain ⟨x,hx⟩ := infinite D
    obtain ⟨w,hw,_⟩ := h x hx
    contradiction
  | cons w ws ih =>
    intro D h
    obtain ⟨K,e⟩ := unary ((eliminate φ).subst w)
    obtain ⟨x,hx⟩ := infinite K
    by_cases t : φ.holds (push (val w (one x)) (one x))
    · exact ⟨w,K,fun y hy => (e x y hx hy).mp t⟩
    · apply ih (D++K)
      intro y hy
      obtain ⟨z,hz,hz'⟩ := h y (fun q => hy (List.mem_append_left _ q))
      rcases List.mem_cons.mp hz with rfl | hz
      · exact False.elim (t ((e x y hx (fun q => hy (List.mem_append_right _ q))).mpr hz'))
      · exact ⟨z,hz,hz'⟩

theorem normal {f : M → M} (df : Definable f) :
    ∃ L : List M, (∃ c, ∀ x, x ∉ L → f x = c) ∨ (∃ p, ∀ x, x ∉ L → f x = act p x) := by
  obtain ⟨φ,h⟩ := df
  obtain ⟨L,_,_,e⟩ := (eliminate φ).splitVar
  have cov (x : M) : ∃ w ∈ L, φ.holds (push (val w (one x)) (one x)) := by
    apply Classical.byContradiction
    intro no
    have a' : Avoid (f x) L (one x) :=
      fun w hw eq => no ⟨w,hw,(h _ _).mpr eq⟩
    obtain ⟨y,hy⟩ := infinite (f x :: L.map (fun w => val w (one x)))
    have b' : Avoid y L (one x) := fun w hw eq =>
      hy (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨w,hw,eq.symm⟩)))
    have key := (e _ _ b').mpr ((e _ _ a').mp ((h _ _).mpr rfl))
    exact hy (List.mem_cons.mpr (Or.inl ((h _ _).mp key).symm))
  obtain ⟨w,K,hw⟩ := finite_cover L φ cov
  refine ⟨K,?_⟩
  match w with
  | .pt z => exact Or.inl ⟨z,fun x hx => (h _ _).mp (hw x hx)⟩
  | .mv p none => exact Or.inr ⟨p,fun x hx => (h _ _).mp (hw x hx)⟩
  | .mv _ (some i) => exact nomatch i

theorem almost_id {f : M → M} (L : List M) (h : ∀ x, x ∉ L → f x = x)
    (hf : Inj f) : Onto f := by
  intro y
  apply Classical.byContradiction
  intro no
  have step (i : Nat) : rep f i y ∈ L := by
    apply Classical.byContradiction
    intro out
    have fix := h _ out
    have eq : rep f i (f y) = rep f i y :=
      (commute_rep f f (fun _ => rfl) i y).symm.trans fix
    exact no ⟨y, rep_inj hf i eq⟩
  have lt (i j : Nat) (hij : i < j) (eq : rep f i y = rep f j y) : False := by
    have e : rep f (j-i) y = y := by
      apply rep_inj hf i
      rw [← rep_add,Nat.sub_add_cancel (by omega),eq]
    rw [show j-i = (j-i-1)+1 by omega,rep] at e
    exact no ⟨_,e⟩
  have strict (i j : Nat) (eq : rep f i y = rep f j y) : i = j := by
    by_cases e : i < j
    · exact False.elim (lt i j e eq)
    by_cases d' : j < i
    · exact False.elim (lt j i d' eq.symm)
    omega
  obtain ⟨i,hi⟩ := escape (fun i => rep f i y) strict L
  exact hi (step i)

theorem almost_iff {f : M → M} (L : List M) (h : ∀ x, x ∉ L → f x = x) :
    Inj f ↔ Onto f := by
  refine ⟨almost_id L h,?_⟩
  intro hf
  let g (x : M) := if x ∈ L then Classical.choose (hf x) else x
  have e (x : M) : f (g x) = x := by
    by_cases k : x ∈ L
    · simp only [g,if_pos k]; exact Classical.choose_spec (hf x)
    · simp only [g,if_neg k]; exact h x k
  have gi : Inj g := fun x y eq => (e x).symm.trans ((congrArg f eq).trans (e y))
  have go := almost_id (f:=g) L (fun x hx => show g x = x by simp [g,hx]) gi
  intro x y eq
  obtain ⟨r,rfl⟩ := go x
  obtain ⟨s,rfl⟩ := go y
  rw [e,e] at eq
  exact congrArg g eq

theorem surjunctive {f : M → M} (hf : Definable f) : Inj f ↔ Onto f := by
  obtain ⟨L,⟨z,h⟩|⟨p,h⟩⟩ := normal hf
  · constructor
    · intro hi
      obtain ⟨x,hx⟩ := infinite L
      obtain ⟨y,hy⟩ := infinite (x::L)
      have ey := h y (fun k => hy (List.mem_cons_of_mem _ k))
      exact False.elim (hy (List.mem_cons.mpr (Or.inl (hi (ey.trans (h x hx).symm)))))
    · intro ho
      obtain ⟨y,hy⟩ := infinite (z::L.map f)
      obtain ⟨x,rfl⟩ := ho y
      by_cases hx : x ∈ L
      · exact False.elim (hy (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))
      · exact False.elim (hy (List.mem_cons.mpr (Or.inl (h x hx))))
  · let g (x : M) := act (inv p) (f x)
    have eg (x : M) : act p (g x) = f x := inv_act _ _
    have key := almost_iff (f:=g) L (by intro x hx; simp [g,h x hx])
    constructor
    · intro hi y
      have gi : Inj g := fun x z e =>
        hi ((eg x).symm.trans ((congrArg (act p) e).trans (eg z)))
      obtain ⟨x,hx⟩ := key.mp gi (act (inv p) y)
      exact ⟨x,(eg x).symm.trans ((congrArg (act p) hx).trans (inv_act _ _))⟩
    · intro ho x z e
      have go : Onto g := by
        intro y
        obtain ⟨w,hw⟩ := ho (act p y)
        exact ⟨w,by simp [g,hw]⟩
      exact key.mpr go (x:=x) (y:=z) (congrArg (act (inv p)) e)

theorem answer_two :
    (∀ {X : Type} (op : X → X → X), Laws2 op → ∀ L : List X,
      (∀ x, x ∈ L) → ∀ x y : X, x = y) ∧
    Laws2 op2 ∧ (∀ L : List M, ∃ x, x ∉ L) ∧
    ∀ f : M → M, Definable f → (Inj f ↔ Onto f) :=
  ⟨fun _ h => collapse h, model2, infinite, fun _ h => surjunctive h⟩

#print axioms Q6.Pair.answer_two
end
end Pair
end Q6
