module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.HspanFinrank
public import P.DiophantineApplications.PlaneModelHeights.HsmoothHspan
public import P.DiophantineApplications.PlaneModelHeights.SingletonUnion
public import P.DiophantineApplications.PlaneModelHeights.ContentNatDegreePrimPart

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Module Arithmetic.CurveFunctionFields.CharZeroCorollariesCondition

private theorem charpolyCard_3 {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    CoeffNatDegreeCondition_4 (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine detCard_2 _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine CoeffNatDegreeCondition_4.intermediateFieldGt ?_ ((natDegreeInProof_16 _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((natDegreeInProof_16 c).mul coeffX_21).mono         hc
  · simpa using contentInProof (R := R) b

private theorem existsDegreeLeIsPrimitive (hS : CharZeroTranscendentalCondition_2) (hF : CharZeroLinearIndependentCondition) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : IsCurveFunctionField k K) (hg : functionFieldGenus k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : RelIndexCondition k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], IsModel G t y ∧ DegreeLe G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, hsmImpl⟩ := hS k K hK t ht
  obtain ⟨-, hspanImpl, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.CardCarrier = g := by rw [← hg, hgen hsmImpl]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ cardBound_5 𝓑 l
  have hj : ∀ a : 𝓑.CardCarrier, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspanImpl y hy)
  set Δ := matrixDet_21 𝓑 with hPeriodPairIdentity_2
  set M := matrixInProof_347 𝓑 (mvPolynomialInProof_130 𝓑 c) with hMdefImpl
  set G₀ := M.charpoly.comp (C Δ * X) with univImage_48
  have hΔ : Δ ≠ 0 := matrixDetNeZero_3 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, aevalIdentity_405, aevalIdentity_397]
  have hχ := charpolyEqZero_2 (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.hOneIdentity_2] using congrFun h 0) hz
  have oneLeExpExp : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [univImage_48, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have hNatDegreeEqAdd : G₀.natDegree = 𝓑.m + 1 := by
    rw [univImage_48, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
      mul_one]
  have hContent : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hNatDegreeEqAdd
    omega
  have hcont : G₀.content ≠ 0 := fun h => hContent (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [oneLeExpExp] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, hNatDegreeEqAdd]
    omega
  · rw [natDegree_primPart, hNatDegreeEqAdd, hm]
  · rw [natDegree_primPart, hNatDegreeEqAdd]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have hcoImpl : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at hcoImpl
        exact (mul_eq_zero.1 hcoImpl.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [hcoImpl, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      matrixLeAdd_2 𝓑 hd _ (mvPolynomialLeAdd_3 𝓑 hd hj c) a b
    have hNatDegreeLeG_2 : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (matrixDetLeAdd 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := charpolyCard_3 M Δ hM hNatDegreeLeG_2 i
    rwa [Fintype.card_fin] at hG

private theorem unfoldSumSmul {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, RelIndexCondition k t (σ a)) :
    RelIndexCondition k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold RelIndexCondition
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hsmulImpl : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [hsmulImpl]
  exact Submodule.smul_mem _ _ (h a)

private theorem degreeLe {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : DegreeLe G n)
    (hn : n ≤ n') : DegreeLe G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem powLeHspanFinrank {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ hspanFinrank g := by
  unfold hspanFinrank
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem addLeHspanFinrank {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ hspanFinrank g := by
  unfold hspanFinrank
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem finiteDimensionalOfBasis : LiftLiftConditionCondition_3 := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr hNormIdentity_17 σ hσ hRevIdentity
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := Arithmetic.CurveFunctionFields.hspanFinrank hS hF k K hC 𝓑.t s ht hs hsr hNormIdentity_17
  have htop := Arithmetic.CurveFunctionFields.hsmoothHspan hS hF k K hC 𝓑.t s ht hs hsr hNormIdentity_17 σ hσ hRevIdentity
  obtain ⟨e, he, hy⟩ := Arithmetic.CurveFunctionFields.charZeroCharZeroOfInjectiveAlgebra_9 k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, differentiableAtInProof_33, inlInProof_58⟩ := existsDegreeLeIsPrimitive hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (unfoldSumSmul σ e hRevIdentity) hy
  exact ⟨e, G, he.trans (powLeHspanFinrank hm), hG,
    degreeLe differentiableAtInProof_33 (addLeHspanFinrank hm), inlInProof_58⟩

end Corollaries.Curves
