module
public import P.EffectiveFunctionFields.BirationalPresentations.AddLePow
public import P.EffectiveFunctionFields.BirationalPresentations.NormEqSubring

public section
noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations
  HgsDvdAlgebraMapIntNormSelfTheory
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData pull)
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

theorem liftCondition_110 : LiftCondition_214 := by
  rintro hH hT - G G' hL hW hS hNS hK hA ι _ _ 𝒟 u g hMinpolyIdentity_4 F _ _ torsionPoints J γ x τ hJImpl hzeroImpl hE hτ hγ hmult
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at torsionPoints hlt
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := hd1Impl.trans torsionPoints
  obtain ⟨t, realInProof_49, hkill⟩ := hK ι 𝒟 g hMinpolyIdentity_4
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, mvPolynomialOptionEquivPolynomial, hkill⟩ := hkill a
  obtain ⟨valuationLtIsAlgebraic, hgs⟩ : ∃ valuationLtIsAlgebraic : ℕ, valuationLtIsAlgebraic = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨valueEqZero_52, hAddIdentity_12⟩ : ∃ valueEqZero_52 : ℕ, valueEqZero_52 = G valuationLtIsAlgebraic + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 valueEqZero_52 two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + valueEqZero_52 with hN
  have hMulIdentityEqSqrt : G N * bs ≤ G' g := by
    refine (mulLePow_66 hL.1 hg1 torsionPoints realInProof_49 ha mvPolynomialOptionEquivPolynomial hgs hbs hB hAddIdentity_12 ?_).trans (hL.2 g)
    have h1 := hMinpolyIdentity_4.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (hH F).1
  have hUnfoldIdentity_3 : ∀ y : 𝓞 F, 0 ≤ varLocalHeight y := fun y => ((hH F).2 y y).2.2.2.1
  have encodeInProof_9 : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, valuationInProof_94, hHRel_2⟩ := addLePow_5 (bs := (bs : ℝ)) hρ encodeInProof_9
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast hMulIdentityEqSqrt) hOneLeLogDiscr hJImpl
  have hJ0Impl : 0 < J := by linarith
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right hJ0Impl).mp ((hUnfoldIdentity_3 (x l)).trans (hτ l).1)
  have hMulIdentity_280 : ∀ n : ℕ, n ≤ valueEqZero_52 → ∀ r : ℝ, r ≤ n * J → r ≤ valueEqZero_52 * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJ0Impl.le)
  have hEx : varLocalHeight (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : Bounded g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (boundedDegree_2 ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 hMinpolyIdentity_4.boundedDegree_26 Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 hJ0Impl.le))
    have e' : V.derivationInProof_2 (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.derivationInProof_2, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨subringInProof_18, hSubringMemDep, hM0Impl, hLogIdentity_56, hNormBound_4, hSubring_12⟩ := normEqSubring hH hE hEx
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at hSubringMemDep hM0Impl hLogIdentity_56 hNormBound_4
  rw [← hd] at hNormBound_4 hSubring_12
  have hBLeSubmoduleSystem : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [hBLeSubmoduleSystem] at hNormBound_4
  have hSubringIdentity_62 : varLocalHeight subringInProof_18 ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have hLLeU : varLocalHeight U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := powLeMul hH (x u) a
    have heImpl := powLeMul hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      hJ0Impl.le)) (Nat.cast_nonneg (α := ℝ) a)
    have hMatrixDistinct := mul_le_mul_of_nonneg_left (hLogIdentity_56 ▸ hNormBound_4) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![subringInProof_18, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![varLocalHeight subringInProof_18 / J, intLogHeight M / J, varLocalHeight U / J] :=
    ⟨_, rfl⟩
  obtain ⟨hZeroGe_2, hγs⟩ : ∃ hZeroGe_2 : ℝ, hZeroGe_2 = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, varLocalHeight (z l) ≤ τ' l * J ∧ τ' l ≤ valueEqZero_52 := by
    have hdivImpl : ∀ (n : ℕ) (y : ℝ), n ≤ valueEqZero_52 → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ valueEqZero_52 :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y hJ0Impl.ne').ge, (div_le_iff₀ hJ0Impl).mpr (hMulIdentity_280 n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ valueEqZero_52))⟩
    · fin_cases i
      · exact hdivImpl _ _ (by omega) hSubringIdentity_62
      · simpa [hLogIdentity_56] using hdivImpl B (intLogHeight M) (by omega) hNormBound_4
      · exact hdivImpl _ _ (by omega) hLLeU
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (mvPolynomialInProof_153 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ valueEqZero_52 ∧
      (∀ m, varLocalHeight ((map (Int.castRingHom (𝓞 F)) (mvPolynomialInProof_153 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (mvPolynomialInProof_153 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := boundedDegreeMvPolynomial_51 (hNS ι 𝒟 g hMinpolyIdentity_4).2.1 hMinpolyIdentity_4.boundedDegree_26 u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (coeffLeLog hq m).trans hHRel_2
    · rw [hz, hU]
      exact evalEqZero_86 _ _ u a e x subringInProof_18 _ (fun i => hzeroImpl _ ⟨i, rfl⟩) hSubringMemDep q
  have hNormDistinct_3 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have hAlgebraMapNeZero : intLogHeight 0 = 0 := by simp [intLogHeight]
    rw [h0, hAlgebraMapNeZero] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) hJ0Impl
    linarith
  have hHRel : ∀ j < 1, (fun _ => 1) j ≤ valueEqZero_52 ∧ 0 ≤ (fun _ : ℕ => hZeroGe_2) j ∧
      (fun _ : ℕ => hZeroGe_2) j + 1 / (valueEqZero_52 : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (intLogHeight (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have hScEqPowLeOne : τ' (.inr 1) = intLogHeight M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ valueEqZero_52 by omega, ?_, ?_⟩
    · rw [hγs, hScEqPowLeOne]
      have := valueNonneg_15 M
      positivity
    · have hzUImpl : z (.inr 2) = U := by rw [hz]; rfl
      have hNLeAdd : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [hzUImpl, hU, map_mul, map_pow, map_pow, hNLeAdd, powEqAdd_11 hNormDistinct_3 (pow_ne_zero _ hM0Impl),
        powEqMul_7 hM0Impl, le_div_iff₀ hJ0Impl, hγs, hScEqPowLeOne]
      exact addBound_327 ha (by omega)          (by omega) hJ0Impl hlt
  obtain ⟨p, hp, s, hPDvdM, hkp, hprodImpl, mvPolynomialInProof_1019⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (mvPolynomialInProof_153 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => hZeroGe_2) M valuationInProof_94 h_size h_rel hHRel hM0Impl (hMulIdentity_280 _ (by omega) _ hNormBound_4)
  have hIsUnitEqBy_10 : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    isUnitInProof_49 s hprodImpl _ (hM ▸ hPDvdM)
  have hIsUnitIdentity_22 : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact isUnitWittVector_5 hPDvdM
  have hRangeIdentity_20 : ∀ i, AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [aevalIdentity_102, hzeroImpl _ ⟨l, rfl⟩, map_zero]
    · rw [aevalIdentity_102]
      exact coeffNeZero_2 (hIsUnitEqBy_10 i)
  have hY : ∀ i : Fin d, ∃ Y B' : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) 2 ι,
      Y ∈ submoduleDep p _ _ τ (a * γ + t * g) ∧ Y ∈ submoduleDep p _ _ 1 k ∧ B' ∈ submoduleDep p _ _ 1 k ∧
      mvPolynomialSubfield p _ 𝒟.E ^ e * (Y - mvPolynomialSubfield p _ (X u) ^ a * B') ∈ submoduleSubfield_9 p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, hPMemSubmoduleDep, hP1, hR1, hP0, hPR⟩ := hmult p (by omega) _ (hRangeIdentity_20 i)
    exact hkill p (ResidueGeometry.PrimeFieldClosure p) (by omega) u τ g γ P R _ (fun l => ⟨inlInProof_57 l, (hτ l).2⟩) hPMemSubmoduleDep hP1
      hR1 hPR (hRangeIdentity_20 i) hP0
  choose Y B' hSubmoduleDepMembership using hY
  have hInlIdentity_32 : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k valuationLtIsAlgebraic (by omega)
    (hMinpolyIdentity_4.boundedDegree_26.1.trans (by omega)) valueEqZero_52 (by omega) p (ResidueGeometry.PrimeFieldClosure p) τ' (a * γ + t * g)
    (fun _ => hZeroGe_2) Y B' (fun i => ⟨hInlIdentity_32 ▸ (hSubmoduleDepMembership i).1, (hSubmoduleDepMembership i).2.1, (hSubmoduleDepMembership i).2.2.1, (hSubmoduleDepMembership i).2.2.2.1⟩)
    (by rw [hγs])
  have hEvalGt_2 : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => aevalIdentity p (fun _ => 2) (ResidueGeometry.PrimeFieldClosure p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (mvPolynomialInProof_153 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => aevalIdentity p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (ResidueGeometry.PrimeFieldClosure p) (l, q.2))
        (mvPolynomialInProof_153 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := mvPolynomialInProof_1019 _ (by rw [hEvalGt_2]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have hpullImpl := ((hT p (ResidueGeometry.PrimeFieldClosure p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (ResidueGeometry.PrimeFieldClosure p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, coeffIdentity_8, hpullImpl]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have hzMImpl : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [hzMImpl]
    exact coeffNeZero_2 (hIsUnitIdentity_22                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (hSubmoduleDepMembership i).2.2.2.2

end Arithmetic.CurveReduction.EffectiveFormImpl
