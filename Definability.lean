import Surjunctive

/- First-order formulas with arbitrary parameters, interpreted on Q6.M.
   A new bound variable has index none. No Mathlib dependency. -/
namespace Q6
open scoped Classical
noncomputable section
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
  | .mul s t, ρ => star (s.val ρ) (t.val ρ)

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
    apply ih (fun x ρ => R (star x (t.val ρ)) ρ)
    intro w
    apply jh (fun y ρ => R (star (val w ρ) y) ρ)
    intro z
    have aux := branch z (.pt none) (h (move a w))
      (branch w (.pt none) (h (move b z))
        (branch z (move a w) (h (move c w))
          (branch z (move j w) (h (move d w)) (h (.pt none)))))
    apply aux.change
    intro ρ
    simp only [star,val_move,show val (Word.pt none) ρ = none from rfl]
    by_cases e : val z ρ = none
    · simp [e]
    by_cases e' : val w ρ = none
    · simp [e,e']
    by_cases m : val z ρ = act a (val w ρ)
    · simp only [if_neg e, if_neg e', if_pos m]
    simp only [if_neg e, if_neg e', if_neg m]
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

theorem answer :
    (∀ {T : Type} (op : T → T → T), Laws op → ∀ L : List T,
      (∀ x, x ∈ L) → ∀ x y : T, x = y) ∧
    Laws star ∧ (∀ L : List M, ∃ x, x ∉ L) ∧
    ∀ f : M → M, Definable f → (Inj f ↔ Onto f) :=
  ⟨fun _ h => finite_trivial h, model, infinite, fun _ h => surjunctive h⟩

#print axioms Q6.answer
end
end Q6
