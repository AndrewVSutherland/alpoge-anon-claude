import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace SmulDivAssocMk'ApplyTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem lieSubIdentity_3 (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : RedAlgebraMapMapAlgebraMapOnFunData d a)
    (c : k) (f : F) : lieSub X n a (c • f) = c • lieSub X n a f + d c • f := by
  rw [lieSub, lieSub, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem lieSubIdentity (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : RedAlgebraMapMapAlgebraMapOnFunData d a)
    (c : Fin r → k) (q : Fin r → F) : lieSub X n a (∑ j, c j • q j) = ∑ j, (c j • lieSub X n a (q j) + d (c j) • q j) := by
  have haddImpl : ∀ f g, lieSub X n a (f + g) = lieSub X n a f + lieSub X n a g := fun f g => by
    simp only [lieSub, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (lieSub X n a) haddImpl) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => lieSubIdentity_3 X n h (c j) (q j)

theorem sumEqMulVec (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [IrreducibleSubmoduleCondition k F]

theorem prodGtIdentity_5 (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, prodGt X n z P l f = L f := by
  obtain ⟨haddImpl, hsmulImpl, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := prodGt X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [prodGt, add_div]
    exact haddImpl _ _ _
  · simp only [prodGt, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact hsmulImpl _ _ _

theorem prodGtEqZero_2 (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : prodGt X n z P (valuationSubringInProof_2 j) f = 0 := by
  obtain ⟨L, hL⟩ := prodGtIdentity_5 hC X P hz n (valuationSubringInProof_2 j)
  obtain ⟨-, -, -, -, hgeImpl, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.oneLeFinrank 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (hgeImpl 0 _).mp h0 _ (by simp [valuationSubringInProof_2]; omega)

end SmulDivAssocMk'ApplyTheory

open SmulDivAssocMk'ApplyTheory

theorem isUnitDet_8 : DerivationConditionCondition := by
  intro _ hC hJImpl k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, mulLeAdd, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at mulLeAdd ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := prodGtIdentity_5 hC X x (hz x hx) n (valuationSubringInProof_2 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (prodGtEqZero_2 hC X x (hz x hx) n j (hq l))
      simp only [hL, lieSubIdentity X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • lieSub X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (mulLeAdd l)
    rw [hp, sumEqMulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, lieSubIdentity X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sumEqMulVec g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, hJImpl k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
