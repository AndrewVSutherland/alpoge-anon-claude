import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix MvPolynomial
open matrixInProof_3 (DepTauCardDepData)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : DepTauCardDepData} {n N : ℕ}

theorem continuousMatrixEq_2 (P : RangeIsAlgClosedCondition A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : MatrixMvPolynomialCondition s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [RangeIsAlgClosedCondition.ad, continuousInProof_2, Matrix.sum_apply, map_sum]

theorem matrixSumApplyEq_3 (L : LieLattice N) (ψ : B →+* B') (x : MatrixMvPolynomialCondition N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem matrixMembershipIdentity_6 (ψ : B →+* B') : (matrixMembership s B).map ψ = matrixMembership s B' := by
  ext i j; by_cases h : i = j <;> simp [matrixMembership, diagonal_apply, h]

theorem mulVecDotProductEq_22 (g : FlipCondition N B) (x : MatrixMvPolynomialCondition N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem sumIdentity_685 (L : LieLattice N) (g : FlipCondition N B) (x : MatrixMvPolynomialCondition N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem ringHomMapMatrix_2 {P : RangeIsAlgClosedCondition A s.N n} {φ : A →+* B} {g : FlipCondition s.N B} (h : matrixSubmoduleZMod P φ g) (ψ : B →+* B') :
    matrixSubmoduleZMod P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, matrixSumApplyEq_3] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [RangeIsAlgClosedCondition.ad, continuousInProof_2, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [RangeIsAlgClosedCondition.ad, continuousInProof_2, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [sumIdentity_685, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, continuousMatrixEq_2, matrixMembershipIdentity_6] at e
    simpa [Function.comp_def] using e

theorem mvPolynomialEqCastRingHom_6 (g : FlipCondition N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (constantCoeffEqAdd (Int.castRingHom B) g Q) = constantCoeffEqAdd (Int.castRingHom B') (g.map ψ) Q := by
  unfold constantCoeffEqAdd
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem subsemiringDep_20 {P : RangeIsAlgClosedCondition A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : FlipCondition s.N B}
    (h : subsemiringDep P 𝒬 φ g) (ψ : B →+* B') : subsemiringDep P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨ringHomMapMatrix_2 h.1 ψ, fun Q hQ => ?_⟩
  rw [← mvPolynomialEqCastRingHom_6, h.2 Q hQ, MvPolynomial.map_map]

theorem castRingHomEqEval_2 (a b : FlipCondition N B) (Q : MvPolynomial (Fin N) ℤ) :
    constantCoeffEqAdd (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (constantCoeffEqAdd (Int.castRingHom B) a Q) := by
  unfold constantCoeffEqAdd
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem castRingHomEqMvPolynomial_4 (Q : MvPolynomial (Fin N) ℤ) :
    constantCoeffEqAdd (Int.castRingHom B) (1 : FlipCondition N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold constantCoeffEqAdd
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem castRingHomEqEval_3 (g : FlipCondition N B) (Q : MvPolynomial (Fin N) ℤ) :
    constantCoeffEqAdd (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold constantCoeffEqAdd
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem isUnitEqMatrixMembership {P : RangeIsAlgClosedCondition A s.N n} {φ : A →+* B} {g g' : FlipCondition s.N B} (hg : matrixSubmoduleZMod P φ g) (hg' : matrixSubmoduleZMod P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * matrixMembership s B = matrixMembership s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with hvImpl
    have hy : y = g' *ᵥ v := by rw [hvImpl, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← hvImpl]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : matrixMembership s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * matrixMembership s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = matrixMembership s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem matrixMulAssoc_6 {P : RangeIsAlgClosedCondition A s.N n} {φ : A →+* B} {g h : FlipCondition s.N B} (hg : matrixSubmoduleZMod P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * matrixMembership s B = matrixMembership s B * h) :
    matrixSubmoduleZMod P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem bIdentity_31 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem iffMatrixMembership {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : FlipCondition s.N k) :
    u * matrixMembership s k = matrixMembership s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [matrixMembership, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact bIdentity_31 h2 _ _ this
  · intro hc
    ext i j
    simp only [matrixMembership, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem algebraMapFactoria : SubalgebraLieCondition := by
  intro hgInProof_3 matInProof_9 hgInProof_4 s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, hsmImpl, hHg_6, hk⟩ := matInProof_9 s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, hstdImpl, hw⟩ := sh.hasFDerivAtIdentity
  obtain ⟨⟨spanBoundSubmodule, hI⟩, -, -⟩ := sh.inv
  obtain ⟨algebraMapInProof, -, hAddLeL⟩ := hgInProof_3 s.N l H hstdImpl
  refine ⟨N₁ * 2 * spanBoundSubmodule.factorial * algebraMapInProof.factorial, by positivity, ?_⟩
  intro p e hp coprimeCard he k _ _ _ x hx
  have hNeInProof : ∀ m : ℕ, m ∣ N₁ * 2 * spanBoundSubmodule.factorial * algebraMapInProof.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact coprimeCard (h0.trans hm)
  have hFactorialDistinct_2 : (N₁ : k) ≠ 0 := hNeInProof _ ⟨2 * spanBoundSubmodule.factorial * algebraMapInProof.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast hNeInProof 2 ⟨N₁ * spanBoundSubmodule.factorial * algebraMapInProof.factorial, by ring⟩
  have hCIdentity_3 : (spanBoundSubmodule.factorial : k) ≠ 0 := hNeInProof _ ⟨N₁ * 2 * algebraMapInProof.factorial, by ring⟩
  have hAlgebraMapLeT : (algebraMapInProof.factorial : k) ≠ 0 := hNeInProof _ ⟨N₁ * 2 * spanBoundSubmodule.factorial, by ring⟩
  have hSubalgebraEqFactorial : ChevalleyGroups.SubringLamCondition spanBoundSubmodule (⊤ : Subring k) := ⟨(spanBoundSubmodule.factorial : k)⁻¹, trivial, inv_mul_cancel₀ hCIdentity_3⟩
  have hSubalgebraEqAlgebraMap : ChevalleyGroups.SubringLamCondition algebraMapInProof (⊤ : Subring k) := ⟨(algebraMapInProof.factorial : k)⁻¹, trivial, inv_mul_cancel₀ hAlgebraMapLeT⟩
  obtain ⟨hex, huniq⟩ := hk k x hFactorialDistinct_2
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set frameInProof : k →+* k := iterateFrobenius k p e with frameIterateFrobenius
  have hLinearIndependentGt : ∀ a, frameInProof a = a ^ p ^ e := fun a => by simp [frameInProof, iterateFrobenius_def]
  have hstalk : frameInProof.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, hLinearIndependentGt, hx]
  have constantHImpl : subsemiringDep P 𝒬 x (g.map frameInProof) := by
    have := subsemiringDep_20 hg frameInProof
    rwa [hstalk] at this
  obtain ⟨hUBound_3, hMem_23, huG⟩ := isUnitEqMatrixMembership hg.1 constantHImpl.1
  have hHcoordEachIdentity : IsUnit (g.map frameInProof).det := (isUnit_iff_isUnit_det _).mp constantHImpl.1.1
  have hCastRingHomEqMvPolynomial : ∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) (g * (g.map frameInProof)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [castRingHomEqEval_2, hg.2 Q hQ, ← constantHImpl.2 Q hQ, ← castRingHomEqEval_2, mul_nonsing_inv _ hHcoordEachIdentity, castRingHomEqMvPolynomial_4]
  have hSupportMonomialIdentity := hI k hSubalgebraEqFactorial (g * (g.map frameInProof)⁻¹)
  have hHrange_3 : g * (g.map frameInProof)⁻¹ ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) ⊤ := by
    rw [hSupportMonomialIdentity.2 μ]
    refine ⟨hSupportMonomialIdentity.1.2 ⟨⟨hUBound_3, by rw [← hL]; exact hMem_23⟩, hCastRingHomEqMvPolynomial⟩, fun i j hij => ?_⟩
    have e1 := (iffMatrixMembership h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, hMorGtIdentity, ht⟩ := hAddLeL (ChevalleyGroups.evalGt ⊤ μ) k frameInProof (p ^ e) 1 hq hSubalgebraEqAlgebraMap (fun a => by simp [hLinearIndependentGt])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ hHrange_3
  have hCardBound_14 := hI k hSubalgebraEqFactorial t
  obtain ⟨realInProof_49, htwImpl⟩ := (hCardBound_14.2 μ).1 hMorGtIdentity
  obtain ⟨⟨htU, htA⟩, hQMembership⟩ := hCardBound_14.1.1 realInProof_49
  have hMatrixMembershipIdentity_2 : t * matrixMembership s k = matrixMembership s k * t := (iffMatrixMembership h2 t).2 fun i j hij => by
    have e1 := htwImpl i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : subsemiringDep P 𝒬 x (t * g) := by
    refine ⟨matrixMulAssoc_6 hg.1 ⟨htU, by rw [hL]; exact htA, hMatrixMembershipIdentity_2⟩, fun Q hQ => ?_⟩
    rw [castRingHomEqEval_2, hQMembership Q hQ, ← castRingHomEqEval_3, hg.2 Q hQ]
  have hfix : (t * g).map frameInProof = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map frameInProof = t * (g * (g.map frameInProof)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ hHcoordEachIdentity, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, hyuImpl⟩ := huniq (t * g) hg'
  have nonnegativeGt : frameInProof.comp y = y := hyuImpl _ ⟨by rw [RingHom.comp_assoc, hy1, hstalk], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have hyqImpl : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) nonnegativeGt
    simpa [hLinearIndependentGt] using e1
  obtain ⟨R', _, ψ, y', het, hy', hHy_11⟩ := hgInProof_4 A R k ι y p e hp he hsmImpl hyqImpl
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, subsemiringDep_20 hHg_6 ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], hHy_11⟩

end PureShimura.IntegralLieConnections
