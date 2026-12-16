module
public import P.ThetaNullHeights.PDerivationLifts.PowMemO

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
open MvPolynomial Arithmetic.V.EffectiveForm Fintype CharZeroPrimeCondition_2

public theorem haveICharP_7 : CharZeroPrimeCondition_2 := by
  intro hIJ hJImpl hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, hQExpansionEqPowerSeries_2, hvalImpl, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S).injective p
  have hFilterGtMvPolynomial : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have hCastRingHomDistinct : (map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    castRingHomNeZero_4 p π.size.2.2.1 hp π.ne_zero.2.2.1
  have hCastRingHomDistinct_3 : map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) π.Δ ≠ 0 := fun h => hCastRingHomDistinct (by rw [h]; simp)
  have hSBound_10 : aeval t π.Δ ≠ 0 := by
    rw [← hFilterGtMvPolynomial]
    exact (map_ne_zero_iff _ hinj).2 hCastRingHomDistinct_3
  have hHomogeneousIdentity_5 := π.homogeneous.1.map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))
  have hdegImpl := hHomogeneousIdentity_5.totalDegree hCastRingHomDistinct_3
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [hdegImpl]; exact hHomogeneousIdentity_5) (by rw [hdegImpl]; exact hCastRingHomDistinct) hg hfp hQExpansionEqPowerSeries_2
  have hAevalIdentity_171 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← hFilterGtMvPolynomial]; exact (hvalImpl _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let MulIdentityMvPolynomialCondition : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have hmapImpl : MulIdentityMvPolynomialCondition.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact hSBound_10.isUnit⟩
  let ev : MulIdentityMvPolynomialCondition.Ring →+* S := (MulIdentityMvPolynomialCondition.lift y hmapImpl).toRingHom
  have hAlgebraMapEqAeval_8 : ∀ g, ev (algebraMap _ MulIdentityMvPolynomialCondition.Ring g) = aeval t g := fun g => (MulIdentityMvPolynomialCondition.lift y hmapImpl).commutes g
  have hLiftXIdentity : ev MulIdentityMvPolynomialCondition.X = y := MulIdentityMvPolynomialCondition.lift_X y hmapImpl
  set logInProof_18 : Fin (n + 2) → MulIdentityMvPolynomialCondition.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) MulIdentityMvPolynomialCondition.Ring (X j) with logAlgebraMap_2
  have hAevalEqAlgebraMap_17 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval logInProof_18 g = algebraMap _ MulIdentityMvPolynomialCondition.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, logInProof_18]
  have hcompH : (aeval logInProof_18).toRingHom = algebraMap _ MulIdentityMvPolynomialCondition.Ring := RingHom.ext hAevalEqAlgebraMap_17
  have realInProof_52 : IsUnit (aeval logInProof_18 π.Δ) := by
    rw [hAevalEqAlgebraMap_17]
    have h2 : IsUnit (Polynomial.aeval MulIdentityMvPolynomialCondition.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval logInProof_18).toRingHom MulIdentityMvPolynomialCondition.X = 0 := by
    rw [hcompH, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := MulIdentityMvPolynomialCondition)).1
  obtain ⟨i₀, j₀, hptImpl⟩ := π.point
  have hP := hptImpl MulIdentityMvPolynomialCondition.Ring logInProof_18 MulIdentityMvPolynomialCondition.X realInProof_52.unit realInProof_52.unit_spec.symm hFH
  set xH : Option ι → MulIdentityMvPolynomialCondition.Ring := fun o => realInProof_52.unit⁻¹.1 * (π.num o).eval₂ (aeval logInProof_18).toRingHom MulIdentityMvPolynomialCondition.X with hxH
  set mkCardIdentity : Fin π.N → MulIdentityMvPolynomialCondition.Ring := fun k => realInProof_52.unit⁻¹.1 * (π.rangeEqTop k).eval₂ (aeval logInProof_18).toRingHom MulIdentityMvPolynomialCondition.X with hHsizeIdentity_2
  have hSpecialisesIdentity_10 : Specialises w (xH ∘ some) := hP.1
  have hBB : ∀ j, logInProof_18 j = ∑ q, (π.ℓ j q : MulIdentityMvPolynomialCondition.Ring) * isHomogeneousEqEval_2 ρ θ u xH q := hP.2.2.1
  have hBaseIdentity_18 : mkCardIdentity ∘ π.base = logInProof_18 := hP.2.2.2.1
  have hProductEqLead : ∀ q, mkCardIdentity (π.product q) = π.lead * isHomogeneousEqEval_2 ρ θ u xH q := hP.2.2.2.2.1
  have hLogEqInfinitePlace_2 : ∀ i, aeval mkCardIdentity (π.rel i) = 0 := hP.2.2.2.2.2.1
  have hEqnIdentity_4 : ∀ k, (π.eqn k).eval₂ (aeval logInProof_18).toRingHom (mkCardIdentity k) = 0 := hP.2.2.2.2.2.2
  have hAevalIdentity_191 : ev.comp (aeval logInProof_18).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [hcompH]; exact RingHom.ext hAlgebraMapEqAeval_8
  have hMonomialEqCoeff : ev (realInProof_52.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun hAevalIdentity_191 π.Δ)
  have hPolynomialMvPolynomial_7 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval logInProof_18).toRingHom MulIdentityMvPolynomialCondition.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, hAevalIdentity_191, hLiftXIdentity]
  have hL : ∀ o, ev (xH o) = encodeBound π t y o := fun o => by
    simp only [xH, encodeBound, map_mul, hMonomialEqCoeff, hPolynomialMvPolynomial_7]
  have hLogIdentity_228 : ∀ j, ev (logInProof_18 j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) MulIdentityMvPolynomialCondition.Ring (X j)) = t j
    rw [hAlgebraMapEqAeval_8, aeval_X]
  have hBaseIdentity_15 : ∀ j, ev (mkCardIdentity (π.base j)) = t j := fun j => by
    rw [show mkCardIdentity (π.base j) = logInProof_18 j from congrFun hBaseIdentity_18 j, hLogIdentity_228]
  have hSpecialisesIdentity : Specialises w (encodeBound π t y ∘ some) := fun g hg => by
    have := congrArg ev (hSpecialisesIdentity_10 g hg)
    rw [mvPolynomialIdentity_7, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (mkCardIdentity k) ∈ O := fun k => by
    refine bMemO_2 O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (mkCardIdentity k)) ?_
    · rw [Polynomial.coeff_map]; exact hAevalIdentity_171 _
    · rw [Polynomial.eval_map, ← hAevalIdentity_191, ← Polynomial.hom_eval₂, hEqnIdentity_4, map_zero]
  set matrixMembership_4 : Fin π.N → O := fun k => ⟨ev (mkCardIdentity k), hint k⟩ with matrixMembership_61
  have hzO : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval matrixMembership_4 g : O) : S) = ev (aeval mkCardIdentity g) := fun g => by
    show algebraMap O S _ = _
    rw [mvPolynomialIdentity_7, mvPolynomialIdentity_7]
    rfl
  have hMvPolynomial_20 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => matrixMembership_4 (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [mvPolynomialIdentity_7]
    exact congrArg (fun x => aeval x g) (funext hBaseIdentity_15)
  have hsmImpl := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (matrixMembership_4 k))
    (fun i => by
      rw [← mvPolynomialIdentity_7, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, hzO, hLogEqInfinitePlace_2, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (matrixMembership_4 k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (matrixMembership_4 (π.base j))) from rfl, ← mvPolynomialIdentity_7,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, hMvPolynomial_20, ← hFilterGtMvPolynomial]
      exact ((hvalImpl _).2).2 hQExpansionEqPowerSeries_2)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (matrixMembership_4 k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (matrixMembership_4 (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← mvPolynomialIdentity_7,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, hMvPolynomial_20, ← hFilterGtMvPolynomial, map_rename] at h0
      exact hres _ (castRingHomNeZero_2 p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((hvalImpl _).2).1 h0))
  have hMatrixGt : CardMatrixCondition_2 (card (Fin (n + 2))) π.rel (ev ∘ mkCardIdentity) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact relIdentity_71 O (n + 2) π.rel matrixMembership_4 hsmImpl
  have hCastGtIdentity : ∀ ξ : Fin (n + 2) → S, ∃ δ, PDerivationLifts.MapAddDepMapMulLeftEqAddData p ev 1 δ ∧ ∀ j, δ (mkCardIdentity (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, hBInProof_11⟩ := hJImpl p (Fin (n + 2)) S MulIdentityMvPolynomialCondition ev ξ
    exact ⟨δ, hδ, fun j => by rw [show mkCardIdentity (π.base j) = logInProof_18 j from congrFun hBaseIdentity_18 j]; exact hBInProof_11 j⟩
  obtain ⟨hMat, hHouseEqBy_4, hOneIdentity_20⟩ := hIJ p MulIdentityMvPolynomialCondition.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev mkCardIdentity π.base π.rel hLogEqInfinitePlace_2 hint hMatrixGt hCastGtIdentity
  set δ : MvPolynomial ι ℤ → S := fun g => hMat (aeval (xH ∘ some) g) with hAddIdentity_8
  have hAevalIdentity_41 : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (encodeBound π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (encodeBound π t y ∘ some) g
      rw [mvPolynomialIdentity_7]
      simp [Function.comp_def, hL]
  have hEncodeBoundEqBy_3 : AevalMvPolynomialCondition p (EffectiveAlgebra.evalEqZero_4 w) (encodeBound π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := hHouseEqBy_4.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [hAevalIdentity_41] at this
    · have hG' : aeval w G = 0 := by simpa [EffectiveAlgebra.evalEqZero_4] using hG
      show hMat (aeval (xH ∘ some) G) = 0
      rw [hSpecialisesIdentity_10 G hG', hHouseEqBy_4.toFunEqZero]
  set modularFormEta : β × α × α → S := isHomogeneousEqEval_2 ρ θ u (encodeBound π t y) with encodeBound_10
  have hBInProof_8 : ∀ q, ev (isHomogeneousEqEval_2 ρ θ u xH q) = modularFormEta q := fun q => by
    simp only [isHomogeneousEqEval_2, modularFormEta, map_mul, map_pow, hL]
  have hMvPolynomialDistinct_3 : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have hSMemO : ∀ q, modularFormEta q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [hProductEqLead, map_mul, map_natCast, hBInProof_8] at h
    rw [← inv_mul_cancel_left₀ hMvPolynomialDistinct_3 (modularFormEta q)]
    exact mul_mem (oMembership_21 p O _) h
  have hAlgebraMapMemO_2 : ∀ q, hMat (isHomogeneousEqEval_2 ρ θ u xH q) ∈ O := fun q => by
    refine oMembership_17 p O hHouseEqBy_4 π.lead _ hMvPolynomialDistinct_3 (by rw [hBInProof_8]; exact hSMemO q) ?_
    rw [← hProductEqLead]
    exact hOneIdentity_20 _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * modularFormEta q := fun j => by
    rw [← hLogIdentity_228, hBB j, map_sum]
    simp only [map_mul, map_intCast, hBInProof_8]
  have ht1Impl : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((hvalImpl _).2).1 h
  obtain ⟨qs, hqs⟩ := valuationEqOne_90 O modularFormEta (π.ℓ 1) hSMemO (by rw [← htS]; exact ht1Impl)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : encodeBound π t y (some (θ a₀)) = 1 := by
    have h := hSpecialisesIdentity (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (encodeBound π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (encodeBound π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (modularFormEta (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hSMemO _)) ?_
    rw [← hqs]
    simp only [modularFormEta, isHomogeneousEqEval_2, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have hEncodeBoundDistinct : encodeBound π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have hEncodeBoundEqBy_2 : ArithmeticAbelianHeightsCondition_82 p O (encodeBound π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨hEncodeBoundDistinct, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set logInProof_21 := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with hCastRingHomNeMapZero
      have icc_28 : ∀ b'', isHomogeneousEqEval_2 ρ θ u xH (qs.1, a', b'') = logInProof_21 * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev logInProof_21 ^ p * hMat (xH (some (θ b''))) + encodeBound π t y (some (θ b'')) ^ p * hMat logInProof_21 ∈ O :=
        fun b'' => by
          rw [← hL, ← hHouseEqBy_4.map_mul, ← icc_28]
          exact hAlgebraMapMemO_2 _
      have hEncodeBoundEqB : ∀ b'', ev logInProof_21 * encodeBound π t y (some (θ b'')) = modularFormEta (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← icc_28, hBInProof_8]
      exact ratFuncMembership O p (by rw [hEncodeBoundEqB]; exact hM) (hE a') (hE b') (by rw [hEncodeBoundEqB]; exact hSMemO _)
  obtain ⟨i', hi'⟩ := hc S O (encodeBound π t y ∘ some) δ a' hSpecialisesIdentity hEncodeBoundEqBy_3 hEncodeBoundEqBy_2 j
  exact powMemO_4 O p ρ b hi' (ha' a) h1 (hSMemO (i', a', a')) (hSMemO (i, a', a'))

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
