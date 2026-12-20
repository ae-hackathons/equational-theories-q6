import Definability
/- Three identities. The parameters y and z below are ordinary universally
   quantified term variables. There is no constant symbol. -/
namespace Q6
noncomputable section
variable {T : Type}

def diagMap (op : T → T → T) (x : T) := op x x
def Az (op : T → T → T) (z x : T) := op x (diagMap op z)
def By (op : T → T → T) (y x : T) := op (diagMap op y) x
def Cz (op : T → T → T) (z x : T) := op x (Az op z x)

structure Three (op : T → T → T) : Prop where
  double : ∀ y z x, By op y (Az op z x) = Az op z (Az op z (By op y x))
  even : ∀ z x, Cz op z (Az op z (Az op z x)) = Az op z (Az op z (Cz op z x))
  recover : ∀ y z x, op (Cz op z (Az op z (By op y x))) (Az op z (Cz op z (By op y x))) = x

theorem commute_aux (l : List T) (full : ∀ x, x ∈ l)
    (A' B' C' : T → T) (bi : Inj B')
    (dbl' : ∀ x, B' (A' x) = A' (A' (B' x)))
    (ev : ∀ x, C' (A' (A' x)) = A' (A' (C' x))) :
    ∀ z, C' (A' z) = A' (C' z) := by
  obtain ⟨n,hn,fix⟩ := common l full B' bi l
  have dbl (k : Nat) (z : T) :
      rep B' (k+1) (A' z) =
      rep (fun t => A' (A' t)) (2^k) (rep B' (k+1) z) := by
    have aux (m : Nat) (t : T) :
        rep B' m (A' t) = rep A' (2^m) (rep B' m t) := by
      induction m generalizing t with
      | zero => rfl
      | succ m ih =>
        rw [show m+1 = 1+m by omega, rep_add, show rep B' 1 (A' t) =
          A' (A' (B' t)) from dbl' _, ih, ih, ← rep_add, Nat.add_comm 1 m,
          Nat.pow_succ, Nat.mul_two]
        rw [Nat.add_comm m 1, rep_add B' 1 m]
        rfl
    rw [aux, Nat.pow_succ, Nat.mul_comm, rep_mul]
    rfl
  cases n with
  | zero => omega
  | succ k =>
    have same (z : T) : A' z = rep (fun t => A' (A' t)) (2^k) z := by
      have e := dbl k z
      rw [fix _ (full _),fix _ (full _)] at e
      exact e
    have comm (z : T) : C' (A' z) = A' (C' z) := by
      rw [same z, same (C' z)]
      exact commute_rep _ _ ev _ _
    exact comm

theorem collapse_three {op : T → T → T} (h : Three op)
    (l : List T) (full : ∀ x, x ∈ l) (x y : T) : x = y := by
  have bi (u : T) : Inj (By op u) := by
    intro s t eq
    rw [← h.recover u x s, ← h.recover u x t, eq]
  have comm := commute_aux l full (Az op x) (By op x) (Cz op x)
    (bi x) (h.double x x) (h.even x)
  let g (t : T) := diagMap op (Cz op x (Az op x t))
  have left (u t : T) : g (By op u t) = t := by
    have e := h.recover u x t
    rw [← comm] at e
    exact e
  have right (t : T) : By op x (g t) = t := by
    obtain ⟨n,hn,fix⟩ := period l full _ (bi x) t
    cases n with
    | zero => contradiction
    | succ k =>
      rw [rep] at fix
      exact (congrArg (By op x) ((congrArg g fix.symm).trans (left x _))).trans fix
  have same (u t : T) : By op u t = By op x t :=
    (right _).symm.trans (congrArg (By op x) (left u t))
  have row (s t : T) : op s t = By op x t := by
    have e : op (g (By op x s)) t = By op x t := same (Cz op x (Az op x (By op x s))) t
    rwa [left] at e
  have const (s : T) : Az op x s = By op x (diagMap op x) := row _ _
  calc
    x = g (By op x x) := (left _ _).symm
    _ = g (By op x y) := by unfold g; rw [const, const (By op x y)]
    _ = y := left _ _

theorem model_three : Three star := by
  have az (z t : M) : Az star z t = A star t := by simp [Az,diagMap,A,diag]
  have by' (y t : M) : By star y t = B star t := by simp [By,diagMap,B,diag]
  have cz (z t : M) : Cz star z t = C star t := by rw [Cz,az,C]
  constructor
  · intro y z x
    simp only [az,by']
    exact model.double x
  · intro z x
    simp only [az,cz]
    exact model.even x
  · intro y z x
    simp only [az,by',cz]
    exact model.recover x

theorem answer_three :
    (∀ {T : Type} (op : T → T → T), Three op → ∀ L : List T,
      (∀ x, x ∈ L) → ∀ x y : T, x = y) ∧
    Three star ∧ (∀ L : List M, ∃ x, x ∉ L) ∧
    ∀ f : M → M, Definable f → (Inj f ↔ Onto f) :=
  ⟨fun _ h => collapse_three h, model_three, infinite, fun _ h => surjunctive h⟩

#print axioms Q6.answer_three
end
end Q6
