module
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition3
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.GroupTheory.Sylow

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Polynomial KaehlerDifferential

private theorem comapEqW_2 {K N : Type} [Field K] [Field N] (f : K →+* N)
    (O : ValuationSubring K) : ∃ V : ValuationSubring N, V.comap f = O := by
  classical
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨B, ?_⟩
  ext c
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hc => ?_, fun hc => hle ⟨c, hc, rfl⟩⟩
  by_contra hvImpl
  have hc0 : c ≠ 0 := by rintro rfl; exact hvImpl O.zero_mem
  have hinv : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hvImpl
  have hmem : f c⁻¹ ∈ (O.toLocalSubring.map f).toSubring := ⟨c⁻¹, hinv, rfl⟩
  set x : (O.toLocalSubring.map f).toSubring := ⟨_, hmem⟩
  have hunit : IsUnit (Subring.inclusion hle x) :=
    IsUnit.of_mul_eq_one (b := (⟨f c, hc⟩ : B))
      (Subtype.ext (by
        change f c⁻¹ * f c = 1
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]))
  obtain ⟨y, hy⟩ := (hloc.map_nonunit x hunit).exists_right_inv
  obtain ⟨c', hc', hcyImpl⟩ := y.2
  have hvalImpl : f c⁻¹ * f c' = 1 := by
    rw [hcyImpl]; exact congrArg Subtype.val hy
  have hcc : c' = c := by
    rw [← map_mul, ← map_one f] at hvalImpl
    have := f.injective hvalImpl
    field_simp at this
    exact this
  exact hvImpl (hcc ▸ hc')

private theorem algebraMapIdentity_140 (L' K N : Type) [Field L'] [Field K] [Field N]
    [Algebra L' K] [Algebra L' N] [Algebra K N] [IsScalarTower L' K N]
    [Algebra.FormallyEtale K N] (D : Derivation L' K K) :
    ∃ SubmoduleNontrivialCondition : Derivation L' N N, ∀ z : K, SubmoduleNontrivialCondition (algebraMap K N z) = algebraMap K N (D z) := by
  let f : Ω[K⁄L'] →ₗ[K] N := (Algebra.linearMap K N).comp D.liftKaehlerDifferential
  let g : Ω[N⁄L'] →ₗ[N] N :=
    (f.liftBaseChange N).comp (tensorKaehlerEquivOfFormallyEtale L' K N).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D L' N), fun x => ?_⟩
  change g (KaehlerDifferential.D L' N (algebraMap K N x)) = _
  simp only [g, f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Algebra.linearMap_apply, Derivation.liftKaehlerDifferential_comp_D]

private theorem evalMemE_2 {L' N : Type} [Field L'] [Field N] [Algebra L' N]
    (E : IntermediateField L' N) {y : N} (hy : y ∈ E) (r : N[X]) (hr : ∀ i, r.coeff i ∈ E) :
    r.eval y ∈ E := by
  rw [eval_eq_sum_range]
  exact E.sum_mem fun i _ => E.mul_mem (hr i) (pow_mem hy i)

private theorem evalMemE_3 {L' N : Type} [Field L'] [Field N] [Algebra L' N]
    (d : Derivation L' N N) (E : IntermediateField L' N) {y : N} (hy : y ∈ E) (r : N[X])
    (hr : ∀ i, r.coeff i ∈ E ∧ d (r.coeff i) ∈ E) :
    d (r.eval y) - (derivative r).eval y * d y ∈ E := by
  rw [r.as_sum_range' (r.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [eval_finsetSum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine E.sum_mem fun i _ => ?_
  rw [eval_monomial, derivative_monomial, eval_monomial, Derivation.leibniz,
    Derivation.leibniz_pow]
  have h : r.coeff i • (i • y ^ (i - 1) • d y) + y ^ i • d (r.coeff i) -
      r.coeff i * (i : N) * y ^ (i - 1) * d y = y ^ i * d (r.coeff i) := by
    simp only [smul_eq_mul, nsmul_eq_mul]; ring
  rw [h]
  exact E.mul_mem (pow_mem hy i) (hr i).2

private theorem henselianLocalRing {R S : Type} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  have : IsLocalRing S := e.isLocalRing
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  have logHeightLeFinrank : ∀ (g : S[X]) (a : S), (g.map e.symm.toRingHom).eval (e.symm a) = e.symm (g.eval a) :=
    fun g a => by rw [eval_map]; exact eval₂_at_apply _ _
  have hmax : ∀ a : S, e.symm a ∈ IsLocalRing.maximalIdeal R ↔ a ∈ IsLocalRing.maximalIdeal S :=
    fun a => by
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        mem_nonunits_iff]
      exact not_congr (isUnit_map_iff e.symm a)
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom) (hf.map _)
    (e.symm a₀) (by rw [logHeightLeFinrank, hmax]; exact h₁)
    (by rw [derivative_map, logHeightLeFinrank]; exact (isUnit_map_iff e.symm _).2 h₂)
  refine ⟨e a, ?_, ?_⟩
  · have h := logHeightLeFinrank f (e a)
    rw [RingEquiv.symm_apply_apply] at h
    rw [IsRoot, ← (e.symm).injective.eq_iff, ← h, map_zero]
    exact ha
  · rw [← hmax, map_sub, RingEquiv.symm_apply_apply]
    exact ha'

private theorem subgroupEqP {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Subgroup G) {k : ℕ} (hP : Nat.card P = p ^ k) :
    ∃ c : ℕ → Subgroup G, (∀ i ≤ k, Nat.card (c i) = p ^ i) ∧ (∀ i < k, c i ≤ c (i + 1)) ∧
      c k = P := by
  have step : ∀ j ≤ k, ∃ c : ℕ → Subgroup G, (∀ i ≤ j, Nat.card (c i) = p ^ i) ∧
      (∀ i < j, c i ≤ c (i + 1)) ∧ ∀ i ≤ j, c i ≤ P := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ => ⊥, fun i hi => by simp [Nat.le_zero.1 hi], fun i hi => by omega,
        fun _ _ => bot_le⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hcc, hcP⟩ := ih (by omega)
      obtain ⟨K, hK, hcKImpl, hKP⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (n := j + 1) hp
        (H := c j) (L := P) (by rw [hc j le_rfl]; exact pow_dvd_pow p (by omega))
        (by rw [hP]; exact pow_dvd_pow p hj) (hcP j le_rfl)
      refine ⟨fun i => if i ≤ j then c i else K, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases h : i ≤ j
        · simp only [h, ↓reduceIte]; exact hc i h
        · simp only [h, ↓reduceIte]; rw [hK]; congr 1; omega
      · by_cases h : i + 1 ≤ j
        · simp only [h, (by omega : i ≤ j), ↓reduceIte]; exact hcc i (by omega)
        · have hij : i = j := by omega
          subst hij
          simp only [le_refl i, h, ↓reduceIte]; exact hcKImpl
      · by_cases h : i ≤ j
        · simp only [h, ↓reduceIte]; exact hcP i h
        · simp only [h, ↓reduceIte]; exact hKP
  obtain ⟨c, hc, hcc, hcP⟩ := step k le_rfl
  exact ⟨c, hc, hcc, Subgroup.eq_of_le_of_card_ge (hcP k le_rfl) (by rw [hc k le_rfl, hP])⟩

private theorem subfieldDvdFinrank (subfieldInProof_4 K0 : Type) [Field subfieldInProof_4] [Field K0] [Algebra subfieldInProof_4 K0]
    [CharZero subfieldInProof_4] [FiniteDimensional subfieldInProof_4 K0] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra K0 N), ∀ (_ : Algebra subfieldInProof_4 N),
      (∀ c : subfieldInProof_4, algebraMap subfieldInProof_4 N c = algebraMap K0 N (algebraMap subfieldInProof_4 K0 c)) →
      IsGalois subfieldInProof_4 N ∧ FiniteDimensional subfieldInProof_4 N ∧
        Nat.card (N ≃ₐ[subfieldInProof_4] N) ∣ (Module.finrank subfieldInProof_4 K0).factorial := by
  classical
  have : Algebra.IsSeparable subfieldInProof_4 K0 := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let pb := Field.powerBasisOfFiniteOfSeparable subfieldInProof_4 K0
  let p := minpoly subfieldInProof_4 pb.gen
  have hSeparableEqIsSeparable : p.Separable := Algebra.IsSeparable.isSeparable subfieldInProof_4 pb.gen
  have hMem_20 : IsGalois subfieldInProof_4 p.SplittingField := IsGalois.of_separable_splitting_field hSeparableEqIsSeparable
  have hfin : FiniteDimensional subfieldInProof_4 p.SplittingField := inferInstance
  have hsplit : (p.map (algebraMap subfieldInProof_4 p.SplittingField)).Splits := SplittingField.splits p
  have : Fact (p.map (algebraMap subfieldInProof_4 p.SplittingField)).Splits := ⟨hsplit⟩
  have hcard : Nat.card (p.SplittingField ≃ₐ[subfieldInProof_4] p.SplittingField) ∣
      (Module.finrank subfieldInProof_4 K0).factorial := by
    have h1 : Nat.card (p.SplittingField ≃ₐ[subfieldInProof_4] p.SplittingField) ∣
        (Nat.card (p.rootSet p.SplittingField)).factorial := by
      rw [← Nat.card_perm]
      exact Subgroup.card_dvd_of_injective (Polynomial.Gal.galActionHom p p.SplittingField)
        (Polynomial.Gal.galActionHom_injective p p.SplittingField)
    refine h1.trans (Nat.factorial_dvd_factorial ?_)
    rw [Nat.card_coe_set_eq]
    refine (ncard_rootSet_le p _).trans ?_
    rw [pb.natDegree_minpoly, ← pb.finrank]
  have hdegImpl : (p.map (algebraMap subfieldInProof_4 p.SplittingField)).degree ≠ 0 := by
    rw [degree_map]; exact (minpoly.degree_pos (Algebra.IsIntegral.isIntegral pb.gen)).ne'
  have hy : aeval (rootOfSplits hsplit hdegImpl) p = 0 := by
    rw [aeval_def, ← eval_map]; exact eval_rootOfSplits hsplit hdegImpl
  let φ : K0 →ₐ[subfieldInProof_4] p.SplittingField := pb.lift _ hy
  let _ : Algebra K0 p.SplittingField := φ.toRingHom.toAlgebra
  have hφc : ∀ c, φ (algebraMap subfieldInProof_4 K0 c) = algebraMap subfieldInProof_4 p.SplittingField c := φ.commutes
  refine ⟨p.SplittingField, inferInstance, inferInstance, fun i hi => ?_⟩
  have hij : SplittingField.instAlgebra_1 p = i :=
    @Algebra.algebra_ext subfieldInProof_4 _ p.SplittingField _ (SplittingField.instAlgebra_1 p) i
      fun c => (hφc c).symm.trans (hi c).symm
  subst hij
  exact ⟨hMem_20, hfin, hcard⟩

theorem primeCharZero : ArithmeticAbelianHeightsCondition_99 := by
  intro splittingFieldInProof L' K' _ _ _ _ δ l hl F O isDiscreteValuationRingComap_4 henselianLocalRingComap hfin hδ D hDF
  classical
  have : Fact l.Prime := ⟨hl⟩
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L' F).injective
  obtain ⟨N, _, _, hN⟩ := subfieldDvdFinrank F K'
  obtain ⟨hMem_20, hAlgebraMapApply, hdivImpl⟩ := hN inferInstance fun c => IsScalarTower.algebraMap_apply F K' N c
  let _ : Algebra L' N := ((algebraMap K' N).comp (algebraMap L' K')).toAlgebra
  have : IsScalarTower L' K' N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L' F N := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F K' N (algebraMap L' F c)]
    rfl
  have : Algebra.IsAlgebraic K' N := Algebra.IsAlgebraic.tower_top (K := F) K'
  have : Algebra.IsSeparable K' N := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K' N := Algebra.FormallyEtale.of_isSeparable K' N
  obtain ⟨valuationSubringInProof_120, appendInProof_8⟩ := comapEqW_2 (algebraMap K' N) O
  obtain ⟨SubmoduleNontrivialCondition, hDN⟩ := algebraMapIdentity_140 L' K' N D
  have hAlgebraMapIdentity_171 : ∀ c : F, algebraMap F N c ∈ F.map (IsScalarTower.toAlgHom L' K' N) := fun c =>
    (IntermediateField.mem_map F).2 ⟨c, c.2, (IsScalarTower.algebraMap_apply F K' N c).symm⟩
  have hToAlgHomIdentity_2 : F.map (IsScalarTower.toAlgHom L' K' N) =
      (⊥ : IntermediateField F N).restrictScalars L' := by
    ext x
    rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map F).1 hx
      exact ⟨⟨z, hz⟩, IsScalarTower.algebraMap_apply F K' N ⟨z, hz⟩⟩
    · rintro ⟨c, rfl⟩
      exact hAlgebraMapIdentity_171 c
  have hrs : ∀ {X Y : IntermediateField F N}, X ≤ Y →
      X.restrictScalars L' ≤ Y.restrictScalars L' := fun h _ hx => h hx
  have hfr : ∀ X : IntermediateField F N,
      Module.finrank (X.restrictScalars L') N = Module.finrank X N := fun _ => rfl
  have hG : Nat.card (N ≃ₐ[F] N) = Module.finrank F N := IsGalois.card_aut_eq_finrank F N
  have hG0Impl : Nat.card (N ≃ₐ[F] N) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨P⟩ : Nonempty (Sylow l (N ≃ₐ[F] N)) := inferInstance
  obtain ⟨c, hc, hcc, hTotalDegreeLePow⟩ := subgroupEqP hl (P : Subgroup (N ≃ₐ[F] N))
    (Sylow.card_eq_multiplicity P)
  set k := (Nat.card (N ≃ₐ[F] N)).factorization l with hk
  have hfix : ∀ H : Subgroup (N ≃ₐ[F] N),
      Module.finrank ((IntermediateField.fixedField H).restrictScalars L') N = Nat.card H :=
    fun H => by rw [hfr]; exact IntermediateField.finrank_fixedField_eq_card H
  let M : ℕ → IntermediateField L' N :=
    fun i => (IntermediateField.fixedField (c (k - i))).restrictScalars L'
  have hFinrankEqCard_2 : ∀ j, Module.finrank (M j) N = Nat.card (c (k - j)) := fun j => hfix _
  have hc0 : c 0 = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hc 0 (Nat.zero_le _), pow_zero])
  have hCardIdentity_159 : Nat.card (N ≃ₐ[F] N) ∣ δ.factorial :=
    hdivImpl.trans (Nat.factorial_dvd_factorial hδ)
  have hUnivIdentity_4 : k ≤ padicValNat l δ.factorial := by
    rw [← Nat.factorization_def _ hl]
    exact (Nat.factorization_le_iff_dvd hG0Impl (Nat.factorial_ne_zero δ)).2 hCardIdentity_159 l
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, valuationSubringInProof_120, SubmoduleNontrivialCondition, M 0, k, M, appendInProof_8,
    hDN, ?_, ?_, rfl, ?_, ?_, hUnivIdentity_4, ?_, ?_⟩
  · rw [hToAlgHomIdentity_2]; exact hrs bot_le
  · intro hdvd
    rw [hToAlgHomIdentity_2] at hdvd
    have hle : (⊥ : IntermediateField F N).restrictScalars L' ≤ M 0 := hrs bot_le
    have hmul := IntermediateField.relfinrank_mul_finrank_top hle
    have hbot : Module.finrank ((⊥ : IntermediateField F N).restrictScalars L') N =
        Nat.card (N ≃ₐ[F] N) := (hfr ⊥).trans (IntermediateField.finrank_bot'.trans hG.symm)
    rw [hFinrankEqCard_2, Nat.sub_zero, hc k le_rfl, hbot] at hmul
    have hordImpl := Nat.ordProj_mul_ordCompl_eq_self (Nat.card (N ≃ₐ[F] N)) l
    rw [← hk] at hordImpl
    have heq : IntermediateField.relfinrank ((⊥ : IntermediateField F N).restrictScalars L')
        (M 0) = Nat.card (N ≃ₐ[F] N) / l ^ k :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos k) (by rw [mul_comm, hmul]; exact hordImpl.symm)
    rw [heq] at hdvd
    exact Nat.not_dvd_ordCompl hl hG0Impl hdvd
  · intro i hi
    have hsub : c (k - (i + 1)) ≤ c (k - i) := by
      have := hcc (k - (i + 1)) (by omega)
      rwa [show k - (i + 1) + 1 = k - i by omega] at this
    have hle : M i ≤ M (i + 1) := hrs (IntermediateField.fixedField_antitone hsub)
    refine ⟨hle, ?_⟩
    have hmul := IntermediateField.relfinrank_mul_finrank_top hle
    rw [hFinrankEqCard_2, hFinrankEqCard_2, show k - i = k - (i + 1) + 1 by omega, hc (k - (i + 1)) (by omega),
      hc (k - (i + 1) + 1) (by omega), pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos _) (hmul.trans (mul_comm _ _))
  · show (IntermediateField.fixedField (c (k - k))).restrictScalars L' = ⊤
    rw [Nat.sub_self, hc0, IntermediateField.fixedField_bot,
      IntermediateField.restrictScalars_top]
  · intro E hE y hy
    set q := minpoly F y with hq
    have hcoefImpl : ∀ i, (q.map (algebraMap F N)).coeff i ∈ E ∧
        SubmoduleNontrivialCondition ((q.map (algebraMap F N)).coeff i) ∈ E := by
      intro i
      rw [coeff_map]
      refine ⟨hE (hAlgebraMapIdentity_171 _), hE ?_⟩
      have h : SubmoduleNontrivialCondition (algebraMap F N (q.coeff i)) =
          algebraMap F N ⟨D (q.coeff i), hDF _ (q.coeff i).2⟩ := by
        rw [IsScalarTower.algebraMap_apply F K' N, IsScalarTower.algebraMap_apply F K' N, hDN]
        rfl
      rw [h]
      exact hAlgebraMapIdentity_171 _
    have h1 := evalMemE_3 SubmoduleNontrivialCondition E hy (q.map (algebraMap F N)) hcoefImpl
    have h0 : (q.map (algebraMap F N)).eval y = 0 := by
      rw [eval_map, ← aeval_def, hq, minpoly.aeval]
    rw [h0, map_zero, zero_sub] at h1
    have ha : (derivative (q.map (algebraMap F N))).eval y ≠ 0 := by
      rw [derivative_map, eval_map, ← aeval_def]
      exact (Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero (minpoly.aeval F y)
    have hamem : (derivative (q.map (algebraMap F N))).eval y ∈ E := by
      refine evalMemE_2 E hy _ fun i => ?_
      rw [coeff_derivative]
      exact E.mul_mem (hcoefImpl (i + 1)).1 (E.add_mem (E.natCast_mem i) E.one_mem)
    have hdy : SubmoduleNontrivialCondition y = -(-((derivative (q.map (algebraMap F N))).eval y * SubmoduleNontrivialCondition y)) /
        (derivative (q.map (algebraMap F N))).eval y := by
      field_simp
    rw [hdy]
    exact E.div_mem (E.neg_mem h1) hamem
  · intro E hE
    have hFinrankIdentity_58 : Module.finrank (F.map (IsScalarTower.toAlgHom L' K' N)) N =
        Module.finrank F N := by
      rw [hToAlgHomIdentity_2]; exact (hfr ⊥).trans IntermediateField.finrank_bot'
    have : FiniteDimensional (F.map (IsScalarTower.toAlgHom L' K' N)) N :=
      Module.finite_of_finrank_pos (by rw [hFinrankIdentity_58]; exact Module.finrank_pos)
    let ψ := IntermediateField.equivMap F (IsScalarTower.toAlgHom L' K' N)
    have hmapImpl : (O.comap (algebraMap F K')).toSubring.map ψ.toRingEquiv.toRingHom =
        (valuationSubringInProof_120.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)).toSubring := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        change algebraMap K' N (a : K') ∈ valuationSubringInProof_120
        rw [← ValuationSubring.mem_comap, appendInProof_8]
        exact ha
      · intro hx
        refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
        change ((ψ.symm x : F) : K') ∈ O
        rw [← appendInProof_8, ValuationSubring.mem_comap]
        change ((ψ (ψ.symm x) : _) : N) ∈ valuationSubringInProof_120
        rw [ψ.apply_symm_apply]
        exact hx
    let e : (O.comap (algebraMap F K')).toSubring ≃+*
        (valuationSubringInProof_120.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)).toSubring :=
      RingEquiv.trans (RingEquiv.subringMap (e := ψ.toRingEquiv)
        (s := (O.comap (algebraMap F K')).toSubring)) (RingEquiv.subringCongr hmapImpl)
    have hIsDiscreteValuationRing_4 : IsDiscreteValuationRing
        (valuationSubringInProof_120.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)) :=
      haveI : IsDiscreteValuationRing (O.comap (algebraMap F K')).toSubring := isDiscreteValuationRingComap_4
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
    have hHenselianLocalRingEqBy : HenselianLocalRing
        (valuationSubringInProof_120.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)) :=
      haveI : HenselianLocalRing (O.comap (algebraMap F K')).toSubring := henselianLocalRingComap
      henselianLocalRing e
    exact splittingFieldInProof L' N _ valuationSubringInProof_120 inferInstance hIsDiscreteValuationRing_4 hHenselianLocalRingEqBy E hE

end Arithmetic.AbelianHeights
