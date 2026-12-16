import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.OneSubCondition
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem blockDiagonalIdentity_3 (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem blockDiagonalIdentity_6 (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : TorsionPoints.subringZMod →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints.subringZMod.subtype

theorem spanIdentity_12 (n : ℕ+) {κ μ : Type} (u : Matrix κ μ TorsionPoints.subringZMod) : TorsionPoints.fractionRingAlgebraMap n u = u.map (ev n) := rfl

theorem mulIdentity_25 (n : ℕ+) (a b : Matrix ι ι TorsionPoints.subringZMod) : TorsionPoints.fractionRingAlgebraMap n (a * b) = TorsionPoints.fractionRingAlgebraMap n a * TorsionPoints.fractionRingAlgebraMap n b := by
  rw [spanIdentity_12, spanIdentity_12, spanIdentity_12, Matrix.map_mul]

theorem derivativeEqNatDegree (n : ℕ+) : TorsionPoints.fractionRingAlgebraMap n (1 : Matrix ι ι TorsionPoints.subringZMod) = 1 := by
  rw [spanIdentity_12, Matrix.map_one _ (map_zero _) (map_one _)]

theorem torsionPointsEqBlockDiagonal (n : ℕ+) (a : Matrix ι ι TorsionPoints.subringZMod) :
    TorsionPoints.fractionRingAlgebraMap n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => TorsionPoints.fractionRingAlgebraMap n a := by
  rw [spanIdentity_12, spanIdentity_12, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem blockDiagonalEqSubmatrix (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem blockDiagonalEqSubmatrix_2 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem submatrixMemTorsionPoints (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ TorsionPoints.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ TorsionPoints.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [blockDiagonalIdentity_6, blockDiagonalEqSubmatrix, blockDiagonalEqSubmatrix_2] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [blockDiagonalIdentity_3, blockDiagonalEqSubmatrix, blockDiagonalEqSubmatrix_2] at h
    exact h

theorem specIdentity_2 (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ TorsionPoints.Hom L L ⊤, φ * TorsionPoints.adjoinEqA (ZMod n) u = TorsionPoints.adjoinEqA (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ TorsionPoints.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * TorsionPoints.adjoinEqA (ZMod n) u =
      TorsionPoints.adjoinEqA (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (submatrixMemTorsionPoints L hu k k')) i) i'
  have e1 := congrFun (congrFun (blockDiagonalEqSubmatrix_2 (TorsionPoints.adjoinEqA (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (blockDiagonalEqSubmatrix (TorsionPoints.adjoinEqA (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def zModMatrix (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem torsionPointsEq_8 (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : zModMatrix n p i k = p (i, k) := rfl

theorem blockDiagonalEqMul_3 (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    zModMatrix n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * zModMatrix n p := by
  ext i k
  simp [torsionPointsEq_8, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem subIdentity_113 (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem sumIdentity_849 (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, zModMatrix n p = (l.map fun s => TorsionPoints.fractionRingAlgebraMap n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, subIdentity_113]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem adjoinLeSubmodule (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) (n : ℕ+) : TorsionPoints.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [blockDiagonalIdentity_3, torsionPointsEqBlockDiagonal, blockDiagonalEqMul_3, hl, sumIdentity_849, List.map_map]
  simp [Function.comp_def, map_mul, mulIdentity_25]

theorem rangeEqIdeal (L : TorsionPoints.EvenAevalIdentityValuationData Γ ι) (X : ℕ) (h : TorsionPoints.Sub (L.pow ι) X) : TorsionPoints.ZXCondition L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (adjoinLeSubmodule L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : zModMatrix n v = 1 := by ext i k; rfl
  have hvImpl : v ∈ S L n := ⟨[1], by rw [hv1]; simp [derivativeEqNatDegree]⟩
  obtain ⟨q, hq⟩ := h2 v hvImpl
  have hc := specIdentity_2 L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, blockDiagonalEqMul_3, hv1, mul_one]

end TorsionPoints.P.OneSubCondition

theorem TorsionPoints.P.evalDistinct : TorsionPoints.OneSubCondition := by
  intro Γ ι _ _ _ L X h
  exact TorsionPoints.P.OneSubCondition.rangeEqIdeal L X h
