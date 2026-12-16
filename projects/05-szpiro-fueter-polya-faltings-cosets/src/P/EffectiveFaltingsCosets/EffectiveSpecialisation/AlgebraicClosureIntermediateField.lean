module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialLeCard
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalNeZero
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.ArithmeticEqAlgebraicIndependent
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace CharZeroCardCondition_2

private theorem aevalIdentity_327 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem algebraicIndependentGtAlgebraMap_7 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have hmapImpl : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (aevalIdentity_327 (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [hmapImpl, map_eq_zero_iff _ hinj] at hP
  simp only [hwTImpl] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with hQEqAdd
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [hQEqAdd, aevalIdentity_327 _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := aevalIdentity_327 (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← hQEqAdd, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem isAlgebraicIntermediateField {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, hH0, -, hH⟩ := hx
  refine not_not.mp fun h => hH0 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem mLeGeneratedCotangent (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (GeneratedCotangent.EffectiveFormImpl.maxInProof_17 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem addBound_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem indicatorIdentity_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (addBound_4 hG b)

theorem generatedCotangentLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (j b : ℕ) :
    (GeneratedCotangent.EffectiveFormImpl.maxInProof_17 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have hidImpl := indicatorIdentity_4 hG
  have hpowImpl : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have weierstrassCurve_31 : ∀ M, GeneratedCotangent.EffectiveFormImpl.maxInProof_17 (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (hidImpl _), hS, hS]
    simp only [GeneratedCotangent.EffectiveFormImpl.maxInProof_17, GeneratedCotangent.EffectiveFormImpl.maxInProof_54, hw]
    refine max_le (Function.id_le_iterate_of_id_le hidImpl 54 M) ?_
    exact (hpowImpl _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (weierstrassCurve_31 _).trans ((hG.1.iterate 54) ih)

theorem generatedCotangentBound {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((GeneratedCotangent.EffectiveFormImpl.maxInProof_17 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := hJImpl.1
  have hidImpl := indicatorIdentity_4 hG
  have hMulIdentity_10 : jump G g ≤ G' g := by simpa using hJImpl.2 g
  refine le_trans ?_ hMulIdentity_10
  have hmono := fun n => hG.1.iterate n
  have hcountImpl : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := addBound_4 hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have hMDivisibility : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have hPowEqLeTrans_5 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le hidImpl (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) hMDivisibility
    nlinarith
  calc G^[50] (G ((GeneratedCotangent.EffectiveFormImpl.maxInProof_17 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((GeneratedCotangent.EffectiveFormImpl.maxInProof_17 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (generatedCotangentLePow hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (addBound_4 hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le hidImpl (by omega) g

theorem aevalIff_82 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem aevalIdentity_69 {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem aevalIdentity_476 {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def algebraicClosureIntermediateField_2 (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem aevalIff_80 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (algebraicClosureIntermediateField_2 E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let ValFrameCondition_2 : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (aevalIff_82 (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective ValFrameCondition_2 q).trans
    (aevalIff_82 L.val Subtype.val_injective ValFrameCondition_2 q).symm

theorem isTranscendenceBasisGt_3 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => algebraicClosureIntermediateField_2 E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => algebraicClosureIntermediateField_2 E w t)) (algebraicClosureIntermediateField_2 E w l)) :
    IsTranscendenceBasis E fun t : T => algebraicClosureIntermediateField_2 E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set subgroupRingAut := IntermediateField.adjoin E (Set.range fun t : T => algebraicClosureIntermediateField_2 E w t)
  have hIsIntegralIdentity_19 : ∀ l, IsIntegral subgroupRingAut (algebraicClosureIntermediateField_2 E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin subgroupRingAut (Set.range (algebraicClosureIntermediateField_2 E w))
  haveI hN : Algebra.IsAlgebraic subgroupRingAut N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact hIsIntegralIdentity_19 l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, subgroupRingAut.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have hIsAlgebraicEqBy_23 : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨hIsAlgebraicEqBy_23⟩
  exact Algebra.IsAlgebraic.trans subgroupRingAut N Ω

end CharZeroCardCondition_2

theorem hcardValuationCondition : LiftConditionValuationCondition := by
  classical
  intro G G' hJImpl hT g ι E _ _ _ x hcard
  have hG : ValuationCondition G := hJImpl.1
  have hL : SizeCalculus.ModelCondition G := hT.1
  have arithmeticEffectiveForm_61 : Field.MvPolynomialSpecialisesCondition := hT.2.1
  have hUnivIdentity_15 : AevalPderivCondition (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v hvImpl _ => funext fun l => hvImpl l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    GeneratedCotangent.EffectiveFormImpl.mvPolynomialLeCard_2 (m₀ := g + 1) hUnivIdentity_15
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (GeneratedCotangent.EffectiveFormImpl.maxInProof_17 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have hGLeM : g + 1 ≤ M := CharZeroCardCondition_2.mLeGeneratedCotangent _ _ _
  have hCardEqBy_19 : Fintype.card ι ≤ M := hcard.trans hGLeM
  have seqInProof : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (CharZeroCardCondition_2.indicatorIdentity_4 hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, hb0Impl, hbT, hb⟩ := GeneratedCotangent.mvPowerSeriesEqZero T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have hAlgebraicIndependentIdentity_11 : AlgebraicIndependent E (fun t : T => w' t) :=
    CharZeroCardCondition_2.algebraicIndependentGtAlgebraMap_7 T x b hbT
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := CharZeroCardCondition_2.algebraicClosureIntermediateField_2 E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hkeyImpl : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (CharZeroCardCondition_2.aevalIff_80 w' q).trans
      (CharZeroCardCondition_2.aevalIff_82 (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have hByIdentity_556 : MvPolynomialAevalCondition_3 E W x := by
    intro q hq
    have h := CharZeroCardCondition_2.aevalIdentity_327 (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(hkeyImpl q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext hb0Impl] at h
    exact h.symm
  have hspec : Specialises W x := by
    intro f hf
    have h := hByIdentity_556 (map (algebraMap ℤ E) f) ((CharZeroCardCondition_2.aevalIdentity_69 W f).trans hf)
    rwa [CharZeroCardCondition_2.aevalIdentity_69] at h
  have hAevalIdentityIdentity_2 := fun i (hi : i ∉ T) => (CharZeroCardCondition_2.aevalIdentity_69 W (ρ i)).symm.trans
    ((hkeyImpl _).2 ((CharZeroCardCondition_2.aevalIdentity_69 b (ρ i)).trans
      ((CharZeroCardCondition_2.aevalIdentity_476 _ _ b (ρ i)).trans (hb i hi))))
  have hAlgebraicIndependentEqHbasis : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val hAlgebraicIndependentIdentity_11
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have hAlgebraicIndependentEqRestrict : AlgebraicIndependent ℚ (fun t : T => W t) := hAlgebraicIndependentEqHbasis.restrictScalars (algebraMap ℚ E).injective
  have hHspecIdentity_4 := arithmeticEffectiveForm_61 ι Ω E T ρ W x hspec hAevalIdentityIdentity_2 hxs
  have hsize : ∀ l, AlgOfSize (G M) (fun t : T => W t) (W l) := hL.t2SpaceEqSource M ι Ω T ρ W hCardEqBy_19 hbs hHspecIdentity_4
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, hByIdentity_556, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (hGLeM.trans (CharZeroCardCondition_2.indicatorIdentity_4 hG M))
  · exact CharZeroCardCondition_2.generatedCotangentBound hJImpl g j hjc
  · exact CharZeroCardCondition_2.isTranscendenceBasisGt_3 w' T hAlgebraicIndependentEqHbasis fun l =>
      CharZeroCardCondition_2.isAlgebraicIntermediateField hAlgebraicIndependentEqHbasis (hsize l)
  · intro h hh hNeInProof
    exact GeneratedCotangent.EffectiveFormImpl.aevalNeZero_12 hL.norm hL.t2SpaceEqSource arithmeticEffectiveForm_61 hxs
      (fun i hi => (hbs i hi).mono seqInProof) (hCardEqBy_19.trans seqInProof) W hspec hAevalIdentityIdentity_2 hAlgebraicIndependentEqRestrict hex h hh hNeInProof

end Corollaries.LogCotangent
