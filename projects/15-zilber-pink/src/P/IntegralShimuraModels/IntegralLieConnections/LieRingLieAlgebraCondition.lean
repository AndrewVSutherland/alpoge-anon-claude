import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix

def LieTraceCondition_3 : Prop := ∀ N (c : Fin N → FlipCondition N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  continuousInProof_2 c h ^ 3 = continuousInProof_2 c h → (∀ z, continuousInProof_2 c z * continuousInProof_2 c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : FlipCondition N ℂ) (C : Fin N → FlipCondition N ℤ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, continuousInProof_2 c (fun r => E r i) * E = E * (C i).map (Int.cast : ℤ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → continuousInProof_2 c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    continuousInProof_2 c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def LieTraceCondition_2 : Prop := ∀ N (c : Fin N → FlipCondition N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  continuousInProof_2 c h ^ 3 = continuousInProof_2 c h → (∀ z, continuousInProof_2 c z * continuousInProof_2 c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : FlipCondition N ℂ) (C : Fin N → FlipCondition N ℚ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, continuousInProof_2 c (fun r => E r i) * E = E * (C i).map (Rat.cast : ℚ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → continuousInProof_2 c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    continuousInProof_2 c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def LieTraceCondition_4 : Prop := ∀ N (c : Fin N → FlipCondition N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  continuousInProof_2 c h ^ 3 = continuousInProof_2 c h → (∀ z, continuousInProof_2 c z * continuousInProof_2 c h = 0 → z = 0) →
  ∃ (ι : Type) (_ : Fintype ι) (l : ℕ) (v : ι → MatrixMvPolynomialCondition N ℂ) (C : ι → ι → ι → ℚ) (wt : ι → Fin l → ℤ)
    (μ : Fin l → ℤ), LinearIndependent ℂ v ∧ Fintype.card ι = N ∧
    (∀ i j, continuousInProof_2 c (v i) *ᵥ v j = ∑ k, ((C i k j : ℚ) : ℂ) • v k) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → continuousInProof_2 c (v i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    ∀ i, continuousInProof_2 c h *ᵥ v i = (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ) • v i

section
variable {N : ℕ}

theorem mulIdentity_1553 (E : FlipCondition N ℂ) (hE : IsUnit E.det) : E⁻¹ * E = 1 ∧ E * E⁻¹ = 1 :=
  ⟨nonsing_inv_mul E hE, mul_nonsing_inv E hE⟩

theorem uEqV_17 (E : FlipCondition N ℂ) (hE : IsUnit E.det) (u v : MatrixMvPolynomialCondition N ℂ) (h : E *ᵥ u = E *ᵥ v) : u = v := by
  have := congrArg (fun w => E⁻¹ *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, nonsing_inv_mul E hE, Matrix.one_mulVec] using this

theorem singleIdentity_117 (M : FlipCondition N ℤ) (j : Fin N) : (M *ᵥ Pi.single j 1) = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem singleIdentity_122 (M : FlipCondition N ℂ) (j : Fin N) : M *ᵥ Pi.single j 1 = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem singleIdentityMatrixEq (E : FlipCondition N ℂ) (hE : IsUnit E.det) (A : Fin N → FlipCondition N ℂ) (C : Fin N → FlipCondition N ℤ)
    (hb : ∀ i, A i * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (hanti : ∀ i j, A i *ᵥ (fun r => E r j) = -(A j *ᵥ (fun r => E r i))) (i j k : Fin N) :
    C i k j = -C j k i := by
  have hvImpl : ∀ i j, A i *ᵥ (fun r => E r j) = E *ᵥ (fun k => ((C i k j : ℤ) : ℂ)) := by
    intro i j
    rw [← singleIdentity_122 E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, singleIdentity_122]
    rfl
  have e := hanti i j
  rw [hvImpl, hvImpl, ← Matrix.mulVec_neg] at e
  have e2 := congrFun (uEqV_17 E hE _ _ e) k
  simp only [Pi.neg_apply] at e2
  exact_mod_cast e2

theorem mulEqSum_19 (E : FlipCondition N ℂ) (hE : IsUnit E.det) (c : Fin N → FlipCondition N ℂ) (C : Fin N → FlipCondition N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (hjacImpl : ∀ x y : MatrixMvPolynomialCondition N ℂ, (∑ a, x a • c a) * (∑ a, y a • c a) - (∑ a, y a • c a) * (∑ a, x a • c a) =
      ∑ a, ((∑ b, x b • c b) *ᵥ y) a • c a) (i j : Fin N) :
    C i * C j - C j * C i = ∑ k, C i k j • C k := by
  obtain ⟨h1, h2⟩ := mulIdentity_1553 E hE
  have hinj : Function.Injective (fun M : FlipCondition N ℤ => M.map (Int.cast : ℤ → ℂ)) :=
    Matrix.map_injective Int.cast_injective
  set Cc : Fin N → FlipCondition N ℂ := fun i => (C i).map (Int.cast : ℤ → ℂ) with hCc
  have hconj : ∀ i, Cc i = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hsum : ∀ y : MatrixMvPolynomialCondition N ℂ, (∑ k, y k • Cc k) = E⁻¹ * (∑ a, (E *ᵥ y) a • c a) * E := by
    intro y
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have hvImpl : (∑ b, E b i • c b) *ᵥ (fun r => E r j) = E *ᵥ (fun k => Cc i k j) := by
    rw [← singleIdentity_122 E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, singleIdentity_122]
  apply hinj
  have hs : (∑ k, C i k j • C k).map (Int.cast : ℤ → ℂ) = ∑ k, Cc i k j • Cc k := by
    ext a b; rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply]; push_cast; simp [hCc]
  have hm : ∀ M M' : FlipCondition N ℤ, (M * M').map (Int.cast : ℤ → ℂ) = M.map Int.cast * M'.map Int.cast :=
    fun M M' => Matrix.map_mul (f := Int.castRingHom ℂ)
  have hsub : ∀ M M' : FlipCondition N ℤ, (M - M').map (Int.cast : ℤ → ℂ) = M.map Int.cast - M'.map Int.cast :=
    fun M M' => map_sub (Int.castRingHom ℂ).mapMatrix M M'
  simp only [hs]
  rw [hsub, hm, hm]
  change Cc i * Cc j - Cc j * Cc i = _
  rw [hsum (fun k => Cc i k j), ← hvImpl]
  have hcol : ∀ i, (fun r => E r i) = E *ᵥ Pi.single i 1 := fun i => (singleIdentity_122 E i).symm
  rw [← hjacImpl (fun r => E r i) (fun r => E r j), hconj i, hconj j]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul, ← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]

theorem powIdentity_874 (E A : FlipCondition N ℂ) (h1 : E⁻¹ * E = 1) (h2 : E * E⁻¹ = 1) (n : ℕ) :
    (E⁻¹ * A * E) ^ n = E⁻¹ * A ^ n * E := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, ih]
    calc E⁻¹ * A ^ n * E * (E⁻¹ * A * E) = E⁻¹ * A ^ n * (E * E⁻¹) * A * E := by
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [h2, Matrix.mul_one, pow_succ, Matrix.mul_assoc]

theorem traceIdentity_98 (c : Fin N → FlipCondition N ℂ) (E : FlipCondition N ℂ) (i j : Fin N) :
    ((∑ a, E a i • c a) * (∑ a, E a j • c a)).trace =
      (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem traceIdentity_114 (E : FlipCondition N ℂ) (hE : IsUnit E.det) (c : Fin N → FlipCondition N ℂ) (C : Fin N → FlipCondition N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ)) (i j : Fin N) :
    ((((C i * C j).trace : ℤ)) : ℂ) = (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  obtain ⟨h1, h2⟩ := mulIdentity_1553 E hE
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← traceIdentity_98]
  have : (((C i * C j).trace : ℤ) : ℂ) = ((C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ)).trace := by
    have hm : (C i * C j).map (Int.cast : ℤ → ℂ) = (C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    rw [← hm]
    simp [Matrix.trace, Matrix.diag]
  rw [this, hconj i, hconj j]
  calc (E⁻¹ * (∑ a, E a i • c a) * E * (E⁻¹ * (∑ a, E a j • c a) * E)).trace
      = (E⁻¹ * ((∑ a, E a i • c a) * (∑ a, E a j • c a) * E)).trace := by
        congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]

end

section
variable {N : ℕ}
theorem sumIdentity_576 (c : Fin N → FlipCondition N ℂ) (x y : MatrixMvPolynomialCondition N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ i, ∑ j, (x i * y j) • (c i * c j - c j * c i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem sumIdentity_594 (c : Fin N → FlipCondition N ℂ) (x y : MatrixMvPolynomialCondition N ℂ) :
    (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) = ∑ i, ∑ j, (x i * y j) • ∑ k, c i k j • c k := by
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  calc _ = ∑ j, ∑ k, ∑ i, (x i * c i k j * y j) • c k := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, (x i * c i k j * y j) • c k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring_nf

theorem sumIdentity_599 (c : Fin N → FlipCondition N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (x y : MatrixMvPolynomialCondition N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k := by
  rw [sumIdentity_576, sumIdentity_594]; simp only [hj]

theorem sumIdentity_602 (c : Fin N → FlipCondition N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x y : MatrixMvPolynomialCondition N ℂ) :
    (∑ i, x i • c i) *ᵥ y = -((∑ i, y i • c i) *ᵥ x) := by
  funext k
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.neg_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha j i k]; ring

theorem sumIdentity_596 (c : Fin N → FlipCondition N ℂ) (E : FlipCondition N ℂ) (y : MatrixMvPolynomialCondition N ℂ) :
    (∑ k, (E *ᵥ y) k • c k) = ∑ i, y i • ∑ k, E k i • c k := by
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
end

section
variable {N : ℕ}
theorem singleMemSubmodule_11 (C : FlipCondition N ℤ) (j : Fin N) (h : ∀ k, k ≠ j → C k j = 0) :
    C *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨C j j, ?_⟩
  funext k
  rw [singleIdentity_117]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, h k hk]

theorem mIdentity_34 (M : FlipCondition N ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by ext; simp

theorem isUnitInProof_114 (E : FlipCondition N ℂ) (hE : IsUnit E.det) : IsUnit E⁻¹ :=
  (Matrix.isUnit_nonsing_inv_iff).mpr ((Matrix.isUnit_iff_isUnit_det E).mpr hE)

theorem powEqZero_66 (E A : FlipCondition N ℂ) (hE : IsUnit E.det) (C : FlipCondition N ℤ) (hA : C.map (Int.cast : ℤ → ℂ) = E⁻¹ * A * E)
    (h3 : A ^ 3 = 0) : C ^ 3 = 0 := by
  obtain ⟨h1, h2⟩ := mulIdentity_1553 E hE
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℂ)) Int.cast_injective
  have hp : (C ^ 3).map (Int.cast : ℤ → ℂ) = (C.map (Int.cast : ℤ → ℂ)) ^ 3 :=
    map_pow (Int.castRingHom ℂ).mapMatrix C 3
  simp only
  rw [hp, hA, powIdentity_874 E _ h1 h2, h3]
  simp

theorem detNeZero_42 (E K : FlipCondition N ℂ) (hE : IsUnit E.det) (hK : K.det ≠ 0) (M : FlipCondition N ℚ)
    (hM : M.map (Rat.cast : ℚ → ℂ) = Eᵀ * K * E) : M.det ≠ 0 := by
  intro h0
  have := congrArg (Rat.castHom ℂ) h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at this
  change (M.map (Rat.cast : ℚ → ℂ)).det = 0 at this
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
  have hE0 : E.det ≠ 0 := hE.ne_zero
  exact hK (by simpa [hE0] using this)
end

section
variable {N : ℕ}
theorem sumIdentity_797 (c : Fin N → FlipCondition N ℂ) (x y z : MatrixMvPolynomialCondition N ℂ) :
    (∑ i, (x i + y i) • c i) *ᵥ z = (∑ i, x i • c i) *ᵥ z + (∑ i, y i • c i) *ᵥ z := by
  simp only [add_smul, Finset.sum_add_distrib]; rw [Matrix.add_mulVec]

theorem sumEqZero_59 (c : Fin N → FlipCondition N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x : MatrixMvPolynomialCondition N ℂ) :
    (∑ i, x i • c i) *ᵥ x = 0 := by
  have e := sumIdentity_602 c ha x x
  have : (2 : ℂ) • ((∑ i, x i • c i) *ᵥ x) = 0 := by
    rw [two_smul]; nth_rewrite 1 [e]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

theorem sumIdentity_731 (c : Fin N → FlipCondition N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (x y z : MatrixMvPolynomialCondition N ℂ) : (∑ i, x i • c i) *ᵥ ((∑ i, y i • c i) *ᵥ z) =
      (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) *ᵥ z + (∑ i, y i • c i) *ᵥ ((∑ i, x i • c i) *ᵥ z) := by
  rw [← sumIdentity_599 c hj, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

theorem sumIdentity_688 (c : Fin N → FlipCondition N ℂ) (t : ℂ) (x y : MatrixMvPolynomialCondition N ℂ) :
    (∑ i, x i • c i) *ᵥ (t • y) = t • ((∑ i, x i • c i) *ᵥ y) := Matrix.mulVec_smul _ _ _

def SubringCarrier_3 (_c : Fin N → FlipCondition N ℂ) : Type := Fin N → ℂ

variable (c : Fin N → FlipCondition N ℂ)
instance SubringCarrier_3.instAddCommGroupInProof : AddCommGroup (SubringCarrier_3 c) := inferInstanceAs (AddCommGroup (Fin N → ℂ))
instance SubringCarrier_3.isIntegralIdeal : Module ℂ (SubringCarrier_3 c) := inferInstanceAs (Module ℂ (Fin N → ℂ))
instance SubringCarrier_3.fderivIdentity_3 : FiniteDimensional ℂ (SubringCarrier_3 c) := inferInstanceAs (FiniteDimensional ℂ (Fin N → ℂ))

variable {c}
@[reducible] def lieRingInProof (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) : LieRing (SubringCarrier_3 c) where
  bracket x y := (∑ i, x i • c i) *ᵥ y
  add_lie x y z := sumIdentity_797 c x y z
  lie_add _ _ _ := Matrix.mulVec_add _ _ _
  lie_self x := sumEqZero_59 c ha x
  leibniz_lie x y z := sumIdentity_731 c hj x y z

@[reducible] def lieAlgebraLieRing (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) :
    @LieAlgebra ℂ (SubringCarrier_3 c) _ (lieRingInProof ha hj) :=
  @LieAlgebra.mk ℂ (SubringCarrier_3 c) _ (lieRingInProof ha hj) (SubringCarrier_3.isIntegralIdeal c) (fun t x y => sumIdentity_688 c t x y)
end

section
variable {N : ℕ} {c : Fin N → FlipCondition N ℂ}
theorem traceIdentity_107 (c : Fin N → FlipCondition N ℂ) (x y : MatrixMvPolynomialCondition N ℂ) :
    ((∑ a, x a • c a) * (∑ b, y b • c b)).trace = x ⬝ᵥ ((of fun a b => (c a * c b).trace) *ᵥ y) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, dotProduct, mulVec, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem xEqZero_63 (K : FlipCondition N ℂ) (hu : IsUnit K.det) (x : MatrixMvPolynomialCondition N ℂ) (h : K *ᵥ x = 0) : x = 0 := by
  have : x = (K⁻¹ * K) *ᵥ x := by rw [nonsing_inv_mul K hu, Matrix.one_mulVec]
  rw [this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem vEqZero_32 (v : MatrixMvPolynomialCondition N ℂ) (h : ∀ k, (Pi.single k 1 : MatrixMvPolynomialCondition N ℂ) ⬝ᵥ v = 0) : v = 0 := by
  funext k; simpa [dotProduct, Pi.single_apply] using h k

theorem lieAlgebraIsKilling_10 (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (hK : (of fun i j => (c i * c j).trace).det ≠ 0) :
    @LieAlgebra.IsKilling ℂ (SubringCarrier_3 c) _ (lieRingInProof ha hj) (lieAlgebraLieRing ha hj) := by
  let _ := lieRingInProof ha hj
  let _ := lieAlgebraLieRing ha hj
  refine LieAlgebra.IsKilling.mk ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  set K : FlipCondition N ℂ := of fun a b => (c a * c b).trace with hLogIdentity_4
  have hkf : ∀ y : SubringCarrier_3 c, killingForm ℂ (SubringCarrier_3 c) y x = (y : Fin N → ℂ) ⬝ᵥ (K *ᵥ (x : Fin N → ℂ)) := by
    intro y
    rw [killingForm_apply_apply]
    have hmapImpl : (LieAlgebra.ad ℂ (SubringCarrier_3 c) y ∘ₗ LieAlgebra.ad ℂ (SubringCarrier_3 c) x) =
        (show SubringCarrier_3 c →ₗ[ℂ] SubringCarrier_3 c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) := by
      refine LinearMap.ext fun z => ?_
      exact Matrix.mulVec_mulVec (m := Fin N) (n := Fin N) (o := Fin N) (show Fin N → ℂ from z)
        (∑ a, y a • c a) (∑ a, x a • c a)
    rw [hmapImpl]
    have ht : LinearMap.trace ℂ (SubringCarrier_3 c) (show SubringCarrier_3 c →ₗ[ℂ] SubringCarrier_3 c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) =
        LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' ((∑ a, y a • c a) * (∑ a, x a • c a))) := rfl
    rw [ht, Matrix.trace_toLin'_eq]
    exact traceIdentity_107 c y x
  have hKx : K *ᵥ (x : Fin N → ℂ) = 0 :=
    vEqZero_32 _ fun k => (hkf (Pi.single k 1 : Fin N → ℂ)).symm.trans (hx _ (LieSubmodule.mem_top _))
  rw [LieSubmodule.mem_bot]
  exact xEqZero_63 K (isUnit_iff_ne_zero.mpr hK) x hKx
end

section
variable {N : ℕ}
theorem mulEqZ_6 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  rw [mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem existsCast_4 (c : Fin N → FlipCondition N ℂ) (E : FlipCondition N ℂ) (PosLinMonLinData : Fin N → FlipCondition N ℚ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (PosLinMonLinData i).map (Rat.cast : ℚ → ℂ)) :
    ∃ (D : ℕ) (ElimZeroCondition : Fin N → FlipCondition N ℤ), 0 < D ∧ (∀ i k j, ElimZeroCondition i k j = 0 ↔ PosLinMonLinData i k j = 0) ∧
      ∀ i, (∑ a, ((D : ℂ) • E) a i • c a) * ((D : ℂ) • E) = ((D : ℂ) • E) * (ElimZeroCondition i).map (Int.cast : ℤ → ℂ) := by
  obtain ⟨D, hD, hz⟩ := mulEqZ_6 (fun t : Fin N × Fin N × Fin N => PosLinMonLinData t.1 t.2.1 t.2.2)
  choose z hz using hz
  refine ⟨D, fun i => Matrix.of fun k j => z (i, k, j), hD, fun i k j => ?_, fun i => ?_⟩
  · have e := hz (i, k, j)
    simp only at e
    simp only [Matrix.of_apply]
    constructor
    · intro h0; rw [h0] at e; simp at e
      rcases e with e | e
      · exact absurd e (by exact_mod_cast hD.ne')
      · exact e
    · intro h0; rw [h0] at e; simp at e; exact_mod_cast e.symm
  · have hmapImpl : (Matrix.of fun k j => z (i, k, j)).map (Int.cast : ℤ → ℂ) = (D : ℂ) • (PosLinMonLinData i).map (Rat.cast : ℚ → ℂ) := by
      ext k j
      have e := congrArg (Rat.cast : ℚ → ℂ) (hz (i, k, j))
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at e
      simp [e]
    rw [hmapImpl]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, hb i]
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
theorem lieSubalgebraIff_3 (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) (y : L) :
    y ∈ LieSubalgebra.engel ℂ h ↔ ⁅h, y⁆ = 0 := by
  rw [LieSubalgebra.mem_engel_iff]
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ n : ℕ, ∀ y : L, (LieAlgebra.ad ℂ L h ^ (n + 1)) y = 0 → ⁅h, y⁆ = 0 := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        have : (LieAlgebra.ad ℂ L h ^ (n + 1)) ⁅h, y⁆ = 0 := by
          rw [pow_succ, Module.End.mul_apply] at hy
          simpa using hy
        exact hs y (ih _ this)
    cases n with
    | zero => simp at hn; subst hn; simp
    | succ n => exact key n y hn
  · intro hy; exact ⟨1, by simpa using hy⟩

theorem isCartanSubalgebraMemH (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) :
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ h ∈ H := by
  set Z := LieSubalgebra.engel ℂ h with spaceInProof_38
  have hZImpl : ∀ y, y ∈ Z ↔ ⁅h, y⁆ = 0 := lieSubalgebraIff_3 h hs
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ Z
  set H' : LieSubalgebra ℂ Z := LieSubalgebra.engel ℂ x with hHImpl
  have hinj : Function.Injective (Z.incl : Z →ₗ⁅ℂ⁆ L) := Subtype.val_injective
  set H : LieSubalgebra ℂ L := H'.map Z.incl with hPInProof_3
  have hmemH : ∀ w : L, w ∈ H ↔ ∃ hw : w ∈ Z, (⟨w, hw⟩ : Z) ∈ H' := by
    intro w
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨v, hvImpl, rfl⟩; exact ⟨v.2, hvImpl⟩
    · rintro ⟨hw, hw'⟩; exact ⟨⟨w, hw⟩, hw', rfl⟩
  have hLieSubalgebraIdentity : h ∈ Z := LieSubalgebra.self_mem_engel ℂ h
  have hByIdentity_629 : (⟨h, hLieSubalgebraIdentity⟩ : Z) ∈ H' := by
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w _
    have : ⁅(⟨h, hLieSubalgebraIdentity⟩ : Z), w⁆ = 0 := by
      apply Subtype.ext
      exact (hZImpl w.1).mp w.2
    rw [this]; exact H'.zero_mem
  refine ⟨H, ⟨?_, ?_⟩, (hmemH h).mpr ⟨hLieSubalgebraIdentity, hByIdentity_629⟩⟩
  · exact (LieEquiv.nilpotent_iff_equiv_nilpotent (LieSubalgebra.equivMapOfInjective _ H' hinj)).mp hx.nilpotent
  · refine le_antisymm ?_ (LieSubalgebra.le_normalizer H)
    intro y hy
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hyh : ⁅y, h⁆ ∈ H := hy h ((hmemH h).mpr ⟨hLieSubalgebraIdentity, hByIdentity_629⟩)
    obtain ⟨hHmemH, _⟩ := (hmemH _).mp hyh
    have hyZ : y ∈ Z := by
      rw [hZImpl]
      apply hs
      have := (hZImpl _).mp hHmemH
      rw [← lie_skew y h, lie_neg, neg_eq_zero] at this
      exact this
    rw [hmemH]
    refine ⟨hyZ, ?_⟩
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w hw
    have hw2Impl : (w : L) ∈ H := (hmemH w).mpr ⟨w.2, hw⟩
    obtain ⟨hb, hb'⟩ := (hmemH _).mp (hy w hw2Impl)
    exact hb'
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

theorem existsNeZeroHxEq {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieAlgebra.IsKilling ℂ L]
    (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (α : LieModule.Weight ℂ H L) : α h = 0 ∨ α h = 1 ∨ α h = -1 := by
  obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
  have hx' : x ∈ LieAlgebra.rootSpace H α := hx
  have e1 : ∀ k : H, ⁅(k : L), x⁆ = α k • x := fun k => by
    have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx' k
    simpa using this
  have e := h3 x
  simp only [e1 h, lie_smul, smul_smul] at e
  have : (α h * α h * α h - α h) • x = 0 := by rw [sub_smul, e, sub_self]
  have hc : α h * α h * α h - α h = 0 := (smul_eq_zero.mp this).resolve_right hx0
  have : α h * (α h - 1) * (α h + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
end

section
variable {N : ℕ} {c : Fin N → FlipCondition N ℂ}
theorem valueEqZero_1342 (A : FlipCondition N ℂ) (hA : A ^ 3 = A) (y : MatrixMvPolynomialCondition N ℂ) (hy : A *ᵥ (A *ᵥ y) = 0) : A *ᵥ y = 0 := by
  rw [← hA, pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

theorem lieSubalgebraMemH (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (h : MatrixMvPolynomialCondition N ℂ)
    (h3 : (∑ i, h i • c i) ^ 3 = ∑ i, h i • c i) :
    ∃ H : @LieSubalgebra ℂ (SubringCarrier_3 c) _ (lieRingInProof ha hj) (lieAlgebraLieRing ha hj),
      @LieSubalgebra.IsCartanSubalgebra ℂ (SubringCarrier_3 c) _ (lieRingInProof ha hj) (lieAlgebraLieRing ha hj) H ∧
      (show SubringCarrier_3 c from h) ∈ H := by
  let _ := lieRingInProof ha hj
  let _ := lieAlgebraLieRing ha hj
  exact isCartanSubalgebraMemH (L := SubringCarrier_3 c) h fun y hy => valueEqZero_1342 _ h3 y hy
end

section
variable {N : ℕ}
theorem matrixCast_19 {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → MatrixMvPolynomialCondition N ℂ) (A : FlipCondition N ℂ) (C : ι → ι → ℚ)
    (hvImpl : ∀ j, A *ᵥ v j = ∑ k, ((C k j : ℚ) : ℂ) • v k) :
    A * (Matrix.of fun r a => v (e a) r) =
      (Matrix.of fun r a => v (e a) r) * (Matrix.of fun k j => C (e k) (e j)).map (Rat.cast : ℚ → ℂ) := by
  ext r j
  have := congrFun (hvImpl (e j)) r
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  rw [this, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem isUnitGtDet_3 {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → MatrixMvPolynomialCondition N ℂ) (hvImpl : LinearIndependent ℂ v) :
    IsUnit (Matrix.of fun r a => v (e a) r).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hvImpl.comp e e.injective
end

section
variable {N : ℕ}
theorem matrixIdentity_1288 {ι : Type} (e : Fin N ≃ ι) (v : ι → MatrixMvPolynomialCondition N ℂ) (A : FlipCondition N ℂ) (d : ι → ℂ)
    (hvImpl : ∀ i, A *ᵥ v i = d i • v i) :
    A * (Matrix.of fun r a => v (e a) r) = (Matrix.of fun r a => v (e a) r) * diagonal (fun a => d (e a)) := by
  ext r a
  have := congrFun (hvImpl (e a)) r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, this]
  ring

theorem univIdentity_111 {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun a _ => e a) (by simp) (fun a₁ _ a₂ _ h => e.injective h) ?_
  intro b hb
  exact ⟨e.symm b, by simpa using hb, by simp⟩
end

section
variable {ι K M N' : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N'] [Module K N']
  {P : RootPairing ι K M N'} (b : P.Base)

theorem fEqG_41 (f g : b.support → ℤ)
    (h : ∑ j : b.support, f j • P.root j = ∑ j : b.support, g j • P.root j) : f = g := by
  have hli : LinearIndependent K (fun j : b.support => P.root j) := b.linearIndepOn_root
  have := Fintype.linearIndependent_iff.mp hli (fun j => ((f j - g j : ℤ) : K)) (by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
    rw [h, sub_self])
  funext j
  have hj := this j
  exact_mod_cast sub_eq_zero.mp (by exact_mod_cast hj)

noncomputable def supportInProof_6 (i : ι) : b.support → ℤ := fun j => (b.exists_root_eq_sum_int i).choose j

theorem rootEqSupport (i : ι) : P.root i = ∑ j : b.support, supportInProof_6 b i j • P.root j := by
  obtain ⟨-, -, h⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rw [h]
  exact (Finset.sum_coe_sort b.support (fun j => (b.exists_root_eq_sum_int i).choose j • P.root j)).symm

theorem supportBound_15 (i : ι) : (∀ j, 0 ≤ supportInProof_6 b i j) ∨ (∀ j, supportInProof_6 b i j ≤ 0) := by
  obtain ⟨-, h, -⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rcases h with h | h
  · exact Or.inl fun j => h.le j
  · exact Or.inr fun j => h.le j

theorem supportIdentity_56 {i j k : ι} (h : P.root k = P.root i + P.root j) :
    supportInProof_6 b k = supportInProof_6 b i + supportInProof_6 b j := by
  apply fEqG_41 b
  rw [← rootEqSupport, h, rootEqSupport b i, rootEqSupport b j, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem supportEqSingle [DecidableEq ι] (i : b.support) : supportInProof_6 b i = Pi.single i 1 := by
  apply fEqG_41 b
  rw [← rootEqSupport]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem iEqJ_31 {i j : ι} (h : supportInProof_6 b i = supportInProof_6 b j) : i = j := by
  apply P.root.injective
  rw [rootEqSupport b i, rootEqSupport b j, h]

theorem supportNeZero_3 (i : ι) [NeZero (2 : K)] : supportInProof_6 b i ≠ 0 := by
  intro h0
  have := rootEqSupport b i
  rw [h0] at this
  simp at this
  exact P.ne_zero i this
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

abbrev LieSubalgebraRootCarrier : Type := ↥(LieSubalgebra.root (H := H))

variable {H} (b : (LieAlgebra.IsKilling.rootSystem H).Base)

def supportInProof_7 : (b.support ⊕ LieSubalgebraRootCarrier H) → (H → ℂ) := Sum.elim (fun _ => 0) (fun α => (α.1 : H → ℂ))

theorem lieAlgebraIsKilling_6 (α : LieSubalgebraRootCarrier H) (x : H) :
    (LieAlgebra.IsKilling.rootSystem H).root α x = (α.1 : H → ℂ) x := by
  rw [LieAlgebra.IsKilling.rootSystem_root_apply]; rfl

theorem supportIdentity_50 {α β : LieSubalgebraRootCarrier H} (h : (β.1 : H → ℂ) = -(α.1 : H → ℂ)) :
    supportInProof_6 b β = -supportInProof_6 b α := by
  apply fEqG_41 b
  rw [← rootEqSupport]
  have e : (LieAlgebra.IsKilling.rootSystem H).root β = -(LieAlgebra.IsKilling.rootSystem H).root α := by
    ext x; rw [lieAlgebraIsKilling_6, LinearMap.neg_apply, lieAlgebraIsKilling_6, h]; rfl
  rw [e, rootEqSupport b α, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, neg_smul]

theorem supportIdentity_31 {α β γ : LieSubalgebraRootCarrier H} (h : (γ.1 : H → ℂ) = (α.1 : H → ℂ) + (β.1 : H → ℂ)) :
    supportInProof_6 b γ = supportInProof_6 b α + supportInProof_6 b β := by
  apply supportIdentity_56 b
  ext x; rw [lieAlgebraIsKilling_6, LinearMap.add_apply, lieAlgebraIsKilling_6, lieAlgebraIsKilling_6, h]; rfl

theorem subtypeLieModuleEq {α β : LieSubalgebraRootCarrier H} (h : (α.1 : H → ℂ) = (β.1 : H → ℂ)) : α = β := by
  apply Subtype.ext
  exact LieModule.Weight.ext fun x => congrFun h x

theorem valueNeZero_617 (α : LieSubalgebraRootCarrier H) : (α.1 : H → ℂ) ≠ 0 := by
  intro h0
  have := (Finset.mem_filter.mp α.2).2
  exact this h0
def supportInProof_8 : (b.support ⊕ LieSubalgebraRootCarrier H) → b.support → ℤ := Sum.elim (fun _ => 0) (supportInProof_6 b)

variable (v : Module.Basis (b.support ⊕ LieSubalgebraRootCarrier H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (hv2Impl : ∀ α : LieSubalgebraRootCarrier H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 hv2Impl

theorem genWeightSpaceMembership (x) : v x ∈ genWeightSpace L (supportInProof_7 b x) := by
  rcases x with i | α
  · rw [hv1]
    change _ ∈ LieAlgebra.rootSpace H 0
    rw [LieAlgebra.rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  · exact hv2Impl α

omit hv1 hv2Impl in
theorem valueEqZero_832 (a : (b.support ⊕ LieSubalgebraRootCarrier H) → ℂ) (y) (c : ℂ)
    (h : ∑ z, a z • v z = c • v y) : ∀ z, z ≠ y → a z = 0 := by
  classical
  have := Fintype.linearIndependent_iff.mp v.linearIndependent (fun z => a z - if z = y then c else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, h, sub_self])
  intro z hz
  simpa [hz] using this z

theorem supportIdentity_49 (χ : H → ℂ) (a : (b.support ⊕ LieSubalgebraRootCarrier H) → ℂ) (hu : ∑ z, a z • v z ∈ genWeightSpace L χ) :
    ∀ z, a z ≠ 0 → supportInProof_7 b z = χ := by
  classical
  set T := ∑ z, (if supportInProof_7 b z = χ then 0 else a z) • v z with hT
  set S := ∑ z, (if supportInProof_7 b z = χ then a z else 0) • v z with hS
  have hST : ∑ z, a z • v z = S + T := by
    rw [hS, hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have hValuationIdentity_2 : S ∈ genWeightSpace L χ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · rw [← hz]; exact SMulMemClass.smul_mem _ (genWeightSpaceMembership b v hv1 hv2Impl z)
    · simp
  have coefficientNormInProof : T ∈ genWeightSpace L χ := by
    have : T = ∑ z, a z • v z - S := by rw [hST]; abel
    rw [this]; exact sub_mem hu hValuationIdentity_2
  have hT2Impl : T ∈ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · simp
    · exact LieSubmodule.mem_iSup_of_mem (supportInProof_7 b z) (LieSubmodule.mem_iSup_of_mem hz
        (SMulMemClass.smul_mem _ (genWeightSpaceMembership b v hv1 hv2Impl z)))
  have hT0Impl : T = 0 := by
    have hd := LieModule.iSupIndep_genWeightSpace ℂ H L χ
    have : T ∈ genWeightSpace L χ ⊓ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := ⟨coefficientNormInProof, hT2Impl⟩
    exact (LieSubmodule.mem_bot _).mp (hd.le_bot this)
  have hz := Fintype.linearIndependent_iff.mp v.linearIndependent _ (hT.symm.trans hT0Impl)
  intro z hz0Impl
  by_contra hNeInProof
  have := hz z
  simp [hNeInProof] at this
  exact hz0Impl this

theorem supportIdentity_48 (C : (b.support ⊕ LieSubalgebraRootCarrier H) → (b.support ⊕ LieSubalgebraRootCarrier H) → (b.support ⊕ LieSubalgebraRootCarrier H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (hNeInProof : C x z y ≠ 0) :
    supportInProof_8 b z = supportInProof_8 b x + supportInProof_8 b y := by
  have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace (genWeightSpaceMembership b v hv1 hv2Impl x) (genWeightSpaceMembership b v hv1 hv2Impl y)
  rw [hC] at hm
  have e := supportIdentity_49 b v hv1 hv2Impl _ _ hm z (by exact_mod_cast hNeInProof)
  rcases x with i | α <;> rcases y with j | β <;> rcases z with k | γ <;>
    simp only [supportInProof_7, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero] at e <;>
    simp only [supportInProof_8, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero]
  · exact absurd e (valueNeZero_617 γ)
  · exact absurd e.symm (valueNeZero_617 β)
  · rw [subtypeLieModuleEq e]
  · exact absurd e.symm (valueNeZero_617 α)
  · rw [subtypeLieModuleEq e]
  · have : (β.1 : H → ℂ) = -(α.1 : H → ℂ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
    rw [supportIdentity_50 b this]; simp
  · exact supportIdentity_31 b e
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base)

theorem xEqInl (x) (h : supportInProof_8 b x = 0) : ∃ i, x = Sum.inl i := by
  rcases x with i | α
  · exact ⟨i, rfl⟩
  · exact absurd h (supportNeZero_3 b α)

theorem xEqY_108 (x y) (h : supportInProof_8 b x = supportInProof_8 b y) (h0 : supportInProof_8 b x ≠ 0) : x = y := by
  rcases x with i | α <;> rcases y with j | β
  · exact absurd rfl h0
  · exact absurd h.symm (supportNeZero_3 b β)
  · exact absurd h (supportNeZero_3 b α)
  · rw [iEqJ_31 b h]

theorem supportNonneg (x) : 0 ≤ supportInProof_8 b x ∨ supportInProof_8 b x ≤ 0 := by
  rcases x with i | α
  · exact Or.inl le_rfl
  · rcases supportBound_15 b α with h | h
    · exact Or.inl fun j => h j
    · exact Or.inr fun j => h j

open Classical in
theorem supportEqSingle_2 (k : b.support) : supportInProof_8 b (Sum.inr k.1) = Pi.single k 1 := supportEqSingle b k

theorem univEqCard_7 [DecidablePred fun x : b.support ⊕ LieSubalgebraRootCarrier H => supportInProof_8 b x = 0] :
    (Finset.univ.filter fun x : b.support ⊕ LieSubalgebraRootCarrier H => supportInProof_8 b x = 0).card = Fintype.card b.support := by
  have : (Finset.univ.filter fun x : b.support ⊕ LieSubalgebraRootCarrier H => supportInProof_8 b x = 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with i | α
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq]
      exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, iff_false]
      exact supportNeZero_3 b α
  rw [this, Finset.card_map, Finset.card_univ]

theorem lieAlgebraEqZero (i j : b.support) :
    ⁅(((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L), (((LieAlgebra.IsKilling.rootSystem H).coroot j : H) : L)⁆ = 0 := by
  rw [← LieSubalgebra.coe_bracket, trivial_lie_zero]; rfl

variable (v : Module.Basis (b.support ⊕ LieSubalgebraRootCarrier H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (hv2Impl : ∀ α : LieSubalgebraRootCarrier H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 hv2Impl

theorem supportIdentity_59 (k : H) (y) : ⁅(k : L), v y⁆ = supportInProof_7 b y k • v y := by
  rcases y with j | β
  · simp only [supportInProof_7, Sum.elim_inl, zero_smul]
    rw [hv1, ← LieSubalgebra.coe_bracket, trivial_lie_zero]
    simp
  · have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hv2Impl β) k
    simpa [supportInProof_7] using this

theorem valueEqZero_1242 (C : (b.support ⊕ LieSubalgebraRootCarrier H) → (b.support ⊕ LieSubalgebraRootCarrier H) → (b.support ⊕ LieSubalgebraRootCarrier H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (hx : supportInProof_8 b x = 0) (hzy : z ≠ y) :
    C x z y = 0 := by
  obtain ⟨i, rfl⟩ := xEqInl b x hx
  have key := supportIdentity_59 b v hv1 hv2Impl ((LieAlgebra.IsKilling.rootSystem H).coroot i) y
  rw [← hv1, hC] at key
  have := valueEqZero_832 b v (fun z => ((C (Sum.inl i) z y : ℚ) : ℂ)) y _ key z hzy
  exact_mod_cast this

theorem supportIdentity_53 (k : H) (n : b.support → ℤ) (hn : ∀ j : b.support, ((j.1).1 : H → ℂ) k = n j) (x) :
    ⁅(k : L), v x⁆ = (((-(supportInProof_8 b x ⬝ᵥ (-n))) : ℤ) : ℂ) • v x := by
  rw [supportIdentity_59 b v hv1 hv2Impl]
  congr 1
  rcases x with i | α
  · simp [supportInProof_7, supportInProof_8]
  · simp only [supportInProof_7, Sum.elim_inr, supportInProof_8]
    have e : (α.1 : H → ℂ) k = (∑ j : b.support, supportInProof_6 b α j • (LieAlgebra.IsKilling.rootSystem H).root j) k := by
      rw [← lieAlgebraIsKilling_6, ← rootEqSupport]
    rw [e, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, lieAlgebraIsKilling_6, hn, zsmul_eq_mul, dotProduct, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_neg, Int.cast_sum, Int.cast_mul]
end

section
variable {N : ℕ}
theorem powTwoPowSuccEq (A : FlipCondition N ℂ) (hA : A ^ 3 = A) (y : MatrixMvPolynomialCondition N ℂ) : A *ᵥ (A *ᵥ (A *ᵥ y)) = A *ᵥ y := by
  have : A * A * A = A := by rw [← pow_two, ← pow_succ, hA]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]

theorem mEqZero_8 (M : FlipCondition N ℂ) (h : ∀ y, M *ᵥ y = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [singleIdentity_122] at this
  simpa using this

theorem powEqZero_26 (A : FlipCondition N ℂ) (h : ∀ y, A *ᵥ (A *ᵥ (A *ᵥ y)) = 0) : A ^ 3 = 0 := by
  apply mEqZero_8
  intro y
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact h y
end

def LieRingLieAlgebraCondition_5 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base),
  ∃ (v : Module.Basis (b.support ⊕ LieSubalgebraRootCarrier H) ℂ L)
    (C : (b.support ⊕ LieSubalgebraRootCarrier H) → (b.support ⊕ LieSubalgebraRootCarrier H) → (b.support ⊕ LieSubalgebraRootCarrier H) → ℚ),
    (∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L)) ∧
    (∀ α : LieSubalgebraRootCarrier H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ)) ∧
    ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z

def LieRingLieAlgebraCondition_4 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ (α : LieSubalgebraRootCarrier H) (x : L), x ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ) → ∀ y : L, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0

section
variable {N : ℕ}
theorem singleCast_4 (L : LieLattice N) (R : Type) [CommRing R] (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  unfold ad
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ i) h
end

theorem hbaseHrank_2 (polynomialPadicAlgCl_2 : LieTraceCondition_3) : LieTraceCondition := by
  intro N c h hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, honeImpl, hcar, toIntegerInProof, hbase, hrank, hh⟩ := polynomialPadicAlgCl_2 N c h hc hK h3 hz
  obtain ⟨h1, h2⟩ := mulIdentity_1553 E hE
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ) := hb
  have hanti : ∀ i j, (∑ a, E a i • c a) *ᵥ (fun r => E r j) = -((∑ a, E a j • c a) *ᵥ (fun r => E r i)) :=
    fun i j => sumIdentity_602 c hc.1 _ _
  have halt := singleIdentityMatrixEq E hE (fun i => ∑ a, E a i • c a) C hb' hanti
  have hjacImpl := mulEqSum_19 E hE c C hb' (sumIdentity_599 c hc.2)
  let L : LieLattice N := ⟨C, halt, hjacImpl⟩
  have hcart : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
    intro i j hi
    rw [singleCast_4, mIdentity_34]
    exact singleMemSubmodule_11 (C i) j fun k hk => hcar i j k hi hk
  let H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l := ⟨L, wt, hgr, honeImpl, hcart⟩
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb' i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have sumBound : ∀ y, ad H.L ℂ y = E⁻¹ * continuousInProof_2 c (E *ᵥ y) * E := by
    intro y
    show (∑ i, y i • (C i).map (Int.cast : ℤ → ℂ)) = E⁻¹ * (∑ k, (E *ᵥ y) k • c k) * E
    rw [sumIdentity_596]
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨l, H, μ, E⁻¹, ⟨?_, ?_, hbase, hrank⟩, isUnitInProof_114 E hE, ?_, ?_⟩
  · refine detNeZero_42 E _ hE hK _ ?_
    ext i j
    rw [← traceIdentity_114 E hE c C hb' i j]
    simp [isKillingDistinct]
    rfl
  · intro i hi
    rw [singleCast_4, mIdentity_34]
    exact powEqZero_66 E (∑ a, E a i • c a) hE (C i) (hconj i) (toIntegerInProof i hi)
  · intro x
    rw [sumBound, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mul_assoc (E⁻¹ * continuousInProof_2 c x) E E⁻¹, h2,
      Matrix.mul_one]
  · have := congrArg (fun M => E⁻¹ * M * E⁻¹) hh
    rw [← Matrix.mul_assoc E⁻¹ E, h1, Matrix.one_mul] at this
    rw [← this, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem hbaseHrank (hq : LieTraceCondition_2) : LieTraceCondition_3 := by
  intro N c h0 hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, honeImpl, hcar, toIntegerInProof, hbase, hrank, hh⟩ := hq N c h0 hc hK h3 hz
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Rat.cast : ℚ → ℂ) := hb
  obtain ⟨D, ElimZeroCondition, hD, hzeroImpl, hbz⟩ := existsCast_4 c E C hb'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨l, (D : ℂ) • E, ElimZeroCondition, wt, μ, ?_, hbz, ?_, honeImpl, ?_, ?_, hbase, hrank, ?_⟩
  · rw [Matrix.det_smul]; exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hD0)) hE
  · intro i j k h1; exact hgr i j k (fun h2 => h1 ((hzeroImpl i k j).mpr h2))
  · intro i j k hi hk; exact (hzeroImpl i k j).mpr (hcar i j k hi hk)
  · intro i hi
    have e : (∑ a, ((D : ℂ) • E) a i • c a) = (D : ℂ) • ∑ a, E a i • c a := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    have h3Impl : (∑ a, E a i • c a) ^ 3 = 0 := toIntegerInProof i hi
    show (∑ a, ((D : ℂ) • E) a i • c a) ^ 3 = 0
    rw [e, smul_pow, h3Impl, smul_zero]
  · rw [Matrix.mul_smul, hh, Matrix.smul_mul]

theorem hbaseHrank_3 (hq : LieTraceCondition_2) : LieTraceCondition := hbaseHrank_2 (hbaseHrank hq)

theorem hcardHbase (hI : LieTraceCondition_4) : LieTraceCondition_2 := by
  intro N c h0 hc hK h3 hz
  obtain ⟨ι, _, l, v, C, wt, μ, hli, hcard, hvImpl, hgr, honeImpl, hcar, toIntegerInProof, hbase, hrank, hh⟩ :=
    hI N c h0 hc hK h3 hz
  classical
  let e : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hcol : ∀ a, (fun r => (Matrix.of fun r a => v (e a) r) r a) = v (e a) := fun a => rfl
  refine ⟨l, Matrix.of fun r a => v (e a) r, fun a => Matrix.of fun k j => C (e a) (e k) (e j),
    fun a => wt (e a), μ, isUnitGtDet_3 e v hli, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    rw [hcol]
    exact matrixCast_19 e v (continuousInProof_2 c (v (e a))) (C (e a)) (hvImpl (e a))
  · intro a j k h1; exact hgr (e a) (e j) (e k) h1
  · intro a b h1 h2; exact e.injective (honeImpl _ _ h1 h2)
  · intro a j k hi hk; exact hcar (e a) (e j) (e k) hi (fun h => hk (e.injective h))
  · intro a hi; rw [hcol]; exact toIntegerInProof (e a) hi
  · intro k; obtain ⟨i, hi⟩ := hbase.1 k; exact ⟨e.symm i, by simpa using hi⟩
  · intro a; exact hbase.2 (e a)
  · convert (univIdentity_111 e (fun i => wt i = 0)).trans hrank
  · exact matrixIdentity_1288 e v (continuousInProof_2 c h0) (fun i => (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ)) hh

theorem hbaseHrankHcardHbase (hI : LieTraceCondition_4) : LieTraceCondition := hbaseHrank_3 (hcardHbase hI)

set_option maxHeartbeats 1000000 in
theorem letILieRing (hA : LieRingLieAlgebraCondition_5) (hB : LieRingLieAlgebraCondition_4) : LieTraceCondition_4 := by
  intro N c h0 hc hK h3 hz
  letI := lieRingInProof hc.1 hc.2
  letI := lieAlgebraLieRing hc.1 hc.2
  haveI := lieAlgebraIsKilling_10 hc.1 hc.2 hK
  have h3Impl : (∑ i, h0 i • c i) ^ 3 = ∑ i, h0 i • c i := h3
  obtain ⟨H, hH, logDiscr_6⟩ := lieSubalgebraMemH hc.1 hc.2 h0 h3Impl
  haveI := hH
  obtain ⟨b⟩ := RootPairing.nonempty_base (LieAlgebra.IsKilling.rootSystem H)
  obtain ⟨v, C, hv1, hv2Impl, hC⟩ := hA (SubringCarrier_3 c) H b
  let mvPolynomialInProof : H := ⟨h0, logDiscr_6⟩
  have hPolynomialIdentity_6 : ∀ y : SubringCarrier_3 c, ⁅(mvPolynomialInProof : SubringCarrier_3 c), ⁅(mvPolynomialInProof : SubringCarrier_3 c), ⁅(mvPolynomialInProof : SubringCarrier_3 c), y⁆⁆⁆ = ⁅(mvPolynomialInProof : SubringCarrier_3 c), y⁆ :=
    fun y => powTwoPowSuccEq _ h3Impl y
  have hvalImpl : ∀ j : b.support, ∃ n : ℤ, ((j.1).1 : H → ℂ) mvPolynomialInProof = n := by
    intro j
    rcases existsNeZeroHxEq mvPolynomialInProof hPolynomialIdentity_6 j.1.1 with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose n hn using hvalImpl
  have hinj : ∀ z : SubringCarrier_3 c, (∀ y : SubringCarrier_3 c, ⁅z, ⁅(mvPolynomialInProof : SubringCarrier_3 c), y⁆⁆ = 0) → z = 0 := by
    intro z hzy
    apply hz z
    apply mEqZero_8
    intro y
    rw [← Matrix.mulVec_mulVec]
    exact hzy y
  let s : Fin (Fintype.card b.support) ≃ b.support := (Fintype.equivFin b.support).symm
  have hwt : ∀ x y : b.support ⊕ LieSubalgebraRootCarrier H, (fun k => supportInProof_8 b x (s k)) = (fun k => supportInProof_8 b y (s k)) →
      supportInProof_8 b x = supportInProof_8 b y := by
    intro x y h; funext j; have := congrFun h (s.symm j); simpa using this
  refine ⟨b.support ⊕ LieSubalgebraRootCarrier H, inferInstance, Fintype.card b.support, fun x => v x, C,
    fun x k => supportInProof_8 b x (s k), fun k => -n (s k), v.linearIndependent, ?_, fun x y => hC x y, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← Module.finrank_eq_card_basis v]; exact Module.finrank_fin_fun ℂ
  · intro x y z hNeInProof; funext k; simp [supportIdentity_48 b v hv1 hv2Impl C hC x y z hNeInProof]
  · intro x y h1 h2
    apply xEqY_108 b x y (hwt x y h1)
    intro h0Impl; apply h2; funext k; simp [h0Impl]
  · intro x y z hx hzy
    apply valueEqZero_1242 b v hv1 hv2Impl C hC x y z _ hzy
    funext j; have := congrFun hx (s.symm j); simpa using this
  · intro x hx
    rcases x with i | α
    · exact absurd (by funext k; rfl) hx
    · apply powEqZero_26
      intro y
      exact hB (SubringCarrier_3 c) H mvPolynomialInProof hPolynomialIdentity_6 hinj α (v (Sum.inr α)) (hv2Impl α) y
  · intro k
    refine ⟨Sum.inr (s k).1, ?_⟩
    funext k'
    classical
    show supportInProof_8 b (Sum.inr (s k).1) (s k') = _
    rw [supportEqSingle_2 b (s k)]
    simp [Pi.single_apply, s.injective.eq_iff]
  · intro x
    rcases supportNonneg b x with h | h
    · exact Or.inl fun k => by simpa using h (s k)
    · exact Or.inr fun k => by simpa using h (s k)
  · have : (Finset.univ.filter fun x : b.support ⊕ LieSubalgebraRootCarrier H => (fun k => supportInProof_8 b x (s k)) = 0) =
        (Finset.univ.filter fun x : b.support ⊕ LieSubalgebraRootCarrier H => supportInProof_8 b x = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; funext j; have := congrFun h (s.symm j); simpa using this
      · intro h; funext k; simp [h]
    rw [this]
    convert univEqCard_7 b
  · intro x
    have e := supportIdentity_53 b v hv1 hv2Impl mvPolynomialInProof n hn x
    have hd : ((fun k => supportInProof_8 b x (s k)) ⬝ᵥ fun k => -n (s k)) = supportInProof_8 b x ⬝ᵥ (-n) := by
      simp only [dotProduct, Pi.neg_apply]
      exact Equiv.sum_comp s (fun j => supportInProof_8 b x j * -n j)
    rw [hd]
    exact e

theorem subringInProof_460 (hA : LieRingLieAlgebraCondition_5) (hB : LieRingLieAlgebraCondition_4) : LieTraceCondition := hbaseHrankHcardHbase (letILieRing hA hB)

section
open LieAlgebra LieModule LieAlgebra.IsKilling

def LieRingLieAlgebraCondition_8 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ α β : Weight ℂ H L, α.IsNonZero → chainLength α β ≤ 2

theorem isNonZeroMemFilter (hG : LieRingLieAlgebraCondition_8) : LieRingLieAlgebraCondition_4 := by
  intro L _ _ _ _ H _ h h3 hinj α x hx y
  have hα : (α.1).IsNonZero := (Finset.mem_filter.mp α.2).2
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0 := by
    intro χ y hy
    have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hx
      (lie_mem_genWeightSpace_of_mem_genWeightSpace hx (lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy))
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let β : Weight ℂ H L := ⟨χ, hχ⟩
    by_contra hNeInProof
    have hspImpl : rootSpace H ((3 : ℤ) • (α.1 : H → ℂ) + β) ≠ ⊥ := by
      intro h0
      have e : (α.1 : H → ℂ) + ((α.1 : H → ℂ) + ((α.1 : H → ℂ) + χ)) = (3 : ℤ) • (α.1 : H → ℂ) + β := by
        change _ = (3 : ℤ) • (α.1 : H → ℂ) + χ
        funext k; simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]; push_cast
        simp only [Pi.mul_apply, Pi.ofNat_apply]; ring
      rw [e] at hm
      change _ ∈ rootSpace H _ at hm
      rw [h0] at hm
      exact hNeInProof ((LieSubmodule.mem_bot _).mp hm)
    rw [rootSpace_zsmul_add_ne_bot_iff α.1 β hα 3] at hspImpl
    have h1 := chainTopCoeff_add_chainBotCoeff α.1 β
    have h2 := hG L H h h3 hinj α.1 β hα
    omega
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, lie_add, h₁, h₂, add_zero]
end

theorem subringInProof_398 (hA : LieRingLieAlgebraCondition_5) (hG : LieRingLieAlgebraCondition_8) : LieTraceCondition := subringInProof_460 hA (isNonZeroMemFilter hG)


section
open LieAlgebra LieModule LieAlgebra.IsKilling

def LieRingLieAlgebraCondition_9 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra], ∃ e : LieSubalgebraRootCarrier H → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : LieSubalgebraRootCarrier H, (γ.1 : H → ℂ) = α.1 + β.1 → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : LieSubalgebraRootCarrier H, (β.1 : H → ℂ) = -(α.1 : H → ℂ) → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L)

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem singleInProof_31 {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → L) (z0 : ι) (c : ℚ) :
    ∑ z, (((Pi.single z0 c : ι → ℚ) z : ℚ) : ℂ) • w z = (c : ℂ) • w z0 := by
  rw [Finset.sum_eq_single z0]
  · simp
  · intro z _ hz; simp [Pi.single_apply, hz]
  · simp

theorem lieAlgebraEqCoroot (b : (LieAlgebra.IsKilling.rootSystem H).Base) (α : LieSubalgebraRootCarrier H) :
    ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) =
      ((coroot α.1 : H) : L) := by
  have h1 := b.coroot_mem_span_int α
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [← rootSystem_coroot_apply, ← hc]
  simp [Int.cast_smul_eq_zsmul]
end

section
open LieAlgebra LieModule LieAlgebra.IsKilling

theorem supportLieAlgebra (hq : LieRingLieAlgebraCondition_9) : LieRingLieAlgebraCondition_5 := by
  intro L _ _ _ _ H _ b
  classical
  obtain ⟨e, he, haddImpl, hneg⟩ := hq L H
  set cr : b.support → L := fun i => (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) with hcrImpl
  set w : b.support ⊕ LieSubalgebraRootCarrier H → L := Sum.elim cr e with hw
  have hind : iSupIndep fun χ : H → ℂ => (genWeightSpace L χ : Submodule ℂ L) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
  have hSubmoduleEqBy_45 : ∀ i, cr i ∈ (genWeightSpace L (0 : H → ℂ) : Submodule ℂ L) := by
    intro i
    change cr i ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L)
    rw [rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  have hLinearIndependentEqBy_4 : LinearIndependent ℂ cr := by
    have h0 : LinearIndependent ℂ (fun i : b.support => ((LieAlgebra.IsKilling.rootSystem H).coroot i : H)) :=
      b.linearIndepOn_coroot
    exact h0.map' H.toSubmodule.subtype (Submodule.ker_subtype _)
  have hInjectiveGtInr : Function.Injective (fun α : LieSubalgebraRootCarrier H => (α.1 : H → ℂ)) := by
    intro α β h; exact subtypeLieModuleEq h
  have hLinearIndependentIdentity_2 : LinearIndependent ℂ e :=
    (hind.comp hInjectiveGtInr).linearIndependent _ (fun α => (he α).1) (fun α => (he α).2)
  have hdis : Disjoint (Submodule.span ℂ (Set.range cr)) (Submodule.span ℂ (Set.range e)) := by
    refine (hind (0 : H → ℂ)).mono ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hSubmoduleEqBy_45 i
    · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
      exact Submodule.mem_iSup_of_mem (α.1 : H → ℂ) (Submodule.mem_iSup_of_mem (valueNeZero_617 α) (he α).1)
  have hli : LinearIndependent ℂ w := hLinearIndependentEqBy_4.sum_type hLinearIndependentIdentity_2 hdis
  have hallImpl : Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) = ⊤ := by
    have hr : (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) =
        (LieAlgebra.IsKilling.rootSystem H).coroot '' (b.support : Set (LieSubalgebraRootCarrier H)) := by
      ext x; simp
    rw [hr, b.span_coroot_support]
    exact RootPairing.IsRootSystem.span_coroot_eq_top
  have hspImpl : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    have htop' : (⨆ χ : H → ℂ, (genWeightSpace L χ : Submodule ℂ L)) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top, LieSubmodule.top_toSubmodule]
    rw [← htop', iSup_le_iff]
    intro χ
    by_cases hValueEqZero_20 : χ = 0
    · subst hValueEqZero_20
      intro x hx
      change x ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L) at hx
      rw [rootSpace_zero_eq] at hx
      have h1 : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) := by
        rw [hallImpl]; exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) h1
      rw [← Submodule.span_image, ← Set.range_comp] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
    · by_cases hbot : genWeightSpace L χ = ⊥
      · rw [hbot]; simp
      · let β : Weight ℂ H L := ⟨χ, hbot⟩
        have hβ : β.IsNonZero := fun h0 => hValueEqZero_20 h0
        let α : LieSubalgebraRootCarrier H := ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
        intro x hx
        have h1 := finrank_rootSpace_eq_one β hβ
        have hex : e α ∈ rootSpace H (β : H → ℂ) := (he α).1
        have hNeInProof : (⟨e α, hex⟩ : rootSpace H (β : H → ℂ)) ≠ 0 := by
          intro h0; apply (he α).2; exact congrArg Subtype.val h0
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hNeInProof).mp h1 ⟨x, hx⟩
        have hx' : x = c • e α := by
          have := congrArg Subtype.val hc; simpa using this.symm
        rw [hx']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr α, rfl⟩)
  have logHeightLeNum : ∀ x y, ∃ q : (b.support ⊕ LieSubalgebraRootCarrier H) → ℚ, ⁅w x, w y⁆ = ∑ z, ((q z : ℚ) : ℂ) • w z := by
    rintro (i | α) (j | β)
    · refine ⟨0, ?_⟩
      simp only [hw, Sum.elim_inl, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero]
      exact lieAlgebraEqZero b i j
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he β).1 ((LieAlgebra.IsKilling.rootSystem H).coroot i)
      have hn := apply_coroot_eq_cast (i.1.1) β.1
      refine ⟨Pi.single (Sum.inr β) (((chainBotCoeff (i.1.1 : H → ℂ) β.1 : ℤ) - (chainTopCoeff (i.1.1 : H → ℂ) β.1 : ℤ) : ℤ) : ℚ), ?_⟩
      rw [singleInProof_31]
      simp only [hw, hcrImpl, Sum.elim_inl, Sum.elim_inr]
      rw [← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rfl
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he α).1 ((LieAlgebra.IsKilling.rootSystem H).coroot j)
      have hn := apply_coroot_eq_cast (j.1.1) α.1
      refine ⟨Pi.single (Sum.inr α) (-(((chainBotCoeff (j.1.1 : H → ℂ) α.1 : ℤ) - (chainTopCoeff (j.1.1 : H → ℂ) α.1 : ℤ) : ℤ) : ℚ)), ?_⟩
      rw [singleInProof_31]
      simp only [hw, hcrImpl, Sum.elim_inl, Sum.elim_inr]
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rw [neg_smul]
    · by_cases hz : (β.1 : H → ℂ) = -(α.1 : H → ℂ)
      · obtain ⟨q0, hq0Impl⟩ := hneg α β hz
        obtain ⟨c, hc⟩ := lieAlgebraEqCoroot b α
        refine ⟨Sum.elim (fun i => q0 * c i) 0, ?_⟩
        simp only [hw, Sum.elim_inr]
        rw [hq0Impl, ← hc, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero,
          add_zero, Finset.smul_sum, smul_smul, Rat.cast_mul, Rat.cast_intCast, hcrImpl]
      · by_cases hγ : ∃ γ : LieSubalgebraRootCarrier H, (γ.1 : H → ℂ) = α.1 + β.1
        · obtain ⟨γ, hγ⟩ := hγ
          obtain ⟨q0, hq0Impl⟩ := haddImpl α β γ hγ
          refine ⟨Pi.single (Sum.inr γ) q0, ?_⟩
          rw [singleInProof_31]; exact hq0Impl
        · refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero, hw, Sum.elim_inr]
          have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace (he α).1 (he β).1
          by_cases hbot : genWeightSpace L ((α.1 : H → ℂ) + (β.1 : H → ℂ)) = ⊥
          · rw [hbot] at hm; exact (LieSubmodule.mem_bot _).mp hm
          · exfalso
            let δ : Weight ℂ H L := ⟨_, hbot⟩
            have hδ : δ.IsNonZero := by
              intro h0
              apply hz
              have h0Impl : (α.1 : H → ℂ) + (β.1 : H → ℂ) = 0 := h0
              funext k
              have := congrFun h0Impl k
              simp only [Pi.add_apply, Pi.zero_apply] at this
              simp only [Pi.neg_apply]
              linear_combination this
            exact hγ ⟨⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩⟩, rfl⟩
  choose C hC using logHeightLeNum
  refine ⟨Module.Basis.mk hli hspImpl, fun x z y => C x y z, ?_, ?_, ?_⟩
  · intro i; rw [Module.Basis.mk_apply]; rfl
  · intro α; rw [Module.Basis.mk_apply]; exact (he α).1
  · intro x y; simp only [Module.Basis.mk_apply]; exact hC x y
end

theorem subringInProof_276 (hq : LieRingLieAlgebraCondition_9) (hG : LieRingLieAlgebraCondition_8) : LieTraceCondition := subringInProof_398 (supportLieAlgebra hq) hG

end PureShimura.IntegralLieConnections
