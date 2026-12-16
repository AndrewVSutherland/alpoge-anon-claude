module
public import P.ThetaIntegralModels.ThetaFunctionCharts.ConeToCommRing
public import P.ThetaIntegralModels.ThetaFunctionCharts.ElimLogMatrix
public import P.ThetaIntegralModels.ThetaFunctionCharts.Subalgebra
public import P.ThetaIntegralModels.GenericSmoothness.SmoothRatFunc
public import P.ThetaIntegralModels.ThetaFunctionCharts.TrdegLeG
public import P.ThetaIntegralModels.ThetaFunctionCharts.Chart

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition TensorProduct

variable {g M : ℕ}

theorem trdegIdentity_17 {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem subalgebraOpensEqZero_3 {M : ℕ} (f : Frame g M) {i j : arithmeticAbelianHeights_4 g} (hij : i ≠ j) :
    subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i (expInProof_5 M (f j))) = 0 := by
  rw [subalgebraOpens_5, subalgebraInProof_12.matrixDependent, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem algebraMapMembership_38 {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    {h : subalgebraOpens g} (hh : h ∈ subalgebraSubalgebraOpens g M)
    (hB : ∀ x : SubalgebraOpensCarrier g, x ∈ (algebraMap B (SubalgebraOpensCarrier g)).range ↔
      ∃ (m : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M ∧ x * subalgebraOpens_7 g h ^ m = subalgebraOpens_7 g F)
    (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (E : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g))
    (hE : ∀ F : subalgebraOpens g, E (subalgebraOpens_7 g F) =
      subalgebraOpens_7 g (subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F)))
    {x : SubalgebraOpensCarrier g} (hx : x ∈ (algebraMap B (SubalgebraOpensCarrier g)).range) :
    E x ∈ (algebraMap B (SubalgebraOpensCarrier g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : subalgebraOpens g → subalgebraOpens g := fun G => subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : subalgebraOpens g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (subalgebraOpensMembership_3 hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (subalgebraOpensMembership_3 hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination subalgebraOpens_7 g h ^ m * h1

theorem trdegBound_14 {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (SubalgebraOpensCarrier g))) {h : subalgebraOpens g} (hh : h ∈ subalgebraSubalgebraOpens g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M ∧
      algebraMap B (SubalgebraOpensCarrier g) b * subalgebraOpens_7 g h ^ m = subalgebraOpens_7 g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (subalgebraSubalgebraOpens g M) := by
  let h' : subalgebraSubalgebraOpens g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : subalgebraSubalgebraOpens g M →+* SubalgebraOpensCarrier g := (subalgebraOpens_7 g).toRingHom.comp (subalgebraSubalgebraOpens g M).val.toRingHom
  have hφ : Function.Injective φ := injectiveSubalgebraOpens.comp Subtype.val_injective
  have hAevalIdentity_29 : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (hAevalIdentity_29.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* SubalgebraOpensCarrier g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (subalgebraSubalgebraOpens g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (subalgebraSubalgebraOpens g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let derivationIdentity_7 : L →ₐ[ℚ] SubalgebraOpensCarrier g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (SubalgebraOpensCarrier g)).toRatAlgHom b ∈ derivationIdentity_7.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : subalgebraSubalgebraOpens g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : subalgebraSubalgebraOpens g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have hpowImpl : φ (s : subalgebraSubalgebraOpens g M) = φ h' ^ m := map_pow φ h' m
    rw [hpowImpl] at hs
    refine mul_right_cancel₀ (pow_ne_zero m hAevalIdentity_29) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ derivationIdentity_7.range :=
        trdeg_le_of_injective (((algebraMap B (SubalgebraOpensCarrier g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective derivationIdentity_7 hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (subalgebraSubalgebraOpens g M) := trdegIdentity_17 hh'

theorem mulBoundInProof_402 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : localizationAwayMap K h ≤ localizationAwayMap K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem powMembership_67 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ localizationAwayMap K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ localizationAwayMap K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have hMatrixBound_9 : (N : K) ∈ localizationAwayMap K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem hMatrixBound_9 l)) (mul_mem hl (pow_mem hMatrixBound_9 k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem algebraMapIdentity_116 (F : subalgebraOpens g) :
    fractionRingSubalgebraOpens g (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F) = subalgebraOpens_7 g F :=
  IsFractionRing.lift_algebraMap _ _

theorem algebraMapEqSubalgebraOpens_2 {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → subalgebraOpens g) :
    fractionRingSubalgebraOpens g (∑ i, (n i : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F i)) =
      subalgebraOpens_7 g (∑ i, (n i : subalgebraOpens g) * F i) := by
  have e : (∑ i, (n i : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F i)) =
      algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) (∑ i, (n i : subalgebraOpens g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (fractionRingSubalgebraOpens g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem algebraMapEqSubalgebraOpens (c : ℕ) (F : subalgebraOpens g) :
    fractionRingSubalgebraOpens g ((c : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F) = c * subalgebraOpens_7 g F := by
  have e : (c : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F =
      algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) ((c : subalgebraOpens g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (fractionRingSubalgebraOpens g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem ConeConeFrameData.finiteTypeInProof_7 (T : ConeConeFrameData g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.ConeCarrier N k) := by
  have : Algebra.FiniteType ℤ T.cone.subalgebraInProof_17 := inferInstance
  have : Algebra.FiniteType T.cone.subalgebraInProof_17 (T.ConeCarrier N k) := by
    unfold ConeConeFrameData.ConeCarrier localizationAwayMap
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.subalgebraInProof_17) inferInstance inferInstance

theorem InjectiveInjectiveAlgebraMapMinor.injectiveAlgebraMap_21 {c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : TrdegCardCondition g M) (T : InjectiveInjectiveAlgebraMapMinor g M c B)
    {h : subalgebraOpens g} (hh : h ∈ subalgebraSubalgebraOpens g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : SubalgebraOpensCarrier g, x ∈ (algebraMap B (SubalgebraOpensCarrier g)).range ↔
      ∃ (m : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M ∧ x * subalgebraOpens_7 g h ^ m = subalgebraOpens_7 g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (SubalgebraOpensCarrier g) (W f) = subalgebraOpens_7 g (subalgebraOpens_3 M f))
    (hspanImpl : Ideal.span (Set.range W) = ⊤) (P : DerivDerivationVolumeMinorData B (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens M))
    (hP : ∀ j f, P.deriv j f = derivationInProof_9 j f) :
    SmoothChartCondition_2 B (algebraMapSubalgebraOpens (g := g) M) ∧ ∀ a, P.ChartDerivCondition a := by
  have hBK : Function.Injective (algebraMap B (SubalgebraOpensCarrier g)) := T.injective
  have : FaithfulSMul B (SubalgebraOpensCarrier g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈ (algebraMap B (SubalgebraOpensCarrier g)).range :=
    fun f => ⟨W f, hW f⟩
  have htBImpl : Algebra.trdeg ℚ B ≤ Fintype.card (arithmeticAbelianHeights_4 g) :=
    (trdegBound_14 hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (chartImpl B (algebraMapSubalgebraOpens (g := g) M) a) ≤ g := fun a =>
    trdegLeG (C := (M ^ 2) ^ g) (valueNeZero_47 M) (fun m hm => by
      have := T.rankIteratedPreimage hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (chartImpl B (algebraMapSubalgebraOpens (g := g) M) a) ∧ P.ChartDerivCondition a := by
    intro a
    choose E hEF hEcImpl using fun (l : Frame g M) (i : arithmeticAbelianHeights_4 g) => T.subalgebraOpensMemChart hM h2 hW' l i a
    refine P.smoothRatFunc (valueNeZero_47 M) a (fun l s => T.null (l s)) W hspanImpl
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => hEcImpl l i b) htBImpl (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.hAlgebraMapEqSubalgebraOpens, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [subalgebraOpensEqZero_3 l hij, map_zero]
    · intro l i b
      exact algebraMapMembership_38 hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem existsOfFiniteFaithfulSMulIffAlgebra {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : SmoothChartCondition_2 (subalgebraInProof_31 (localizationAwayMap K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → SmoothChartCondition_2 (localizationAwayMap K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (localizationAwayMap K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (localizationAwayMap K h) := by
    unfold localizationAwayMap
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (localizationAwayMap K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (localizationAwayMap K h) (subalgebraInProof_31 (localizationAwayMap K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => existsSSubmonoid (B := localizationAwayMap K h) (B' := subalgebraInProof_31 (localizationAwayMap K h) K)
    (Algebra.algebraMapSubmonoid (localizationAwayMap K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have extInProof_15 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := mulBoundInProof_402 (K := K) h extInProof_15
  let _ : Algebra (localizationAwayMap K h) (localizationAwayMap K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (localizationAwayMap K h) (localizationAwayMap K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : localizationAwayMap K h, ((algebraMap (localizationAwayMap K h) (localizationAwayMap K ((N : R) * h)) b : localizationAwayMap K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have hNu : IsUnit (N : localizationAwayMap K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ localizationAwayMap K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : localizationAwayMap K h)) (localizationAwayMap K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact hNu.pow k
    · intro z
      obtain ⟨k, hk⟩ := powMembership_67 h extInProof_15 z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : localizationAwayMap K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (localizationAwayMap K h) (localizationAwayMap K ((N : R) * h)) ((N : localizationAwayMap K h) ^ k) : localizationAwayMap K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : localizationAwayMap K h)) (localizationAwayMap K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : localizationAwayMap K ((N : R) * h)) = (n c : localizationAwayMap K ((N : R) * h)) * (k : localizationAwayMap K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : localizationAwayMap K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ hNu)

namespace ConeConeFrameData

variable (T : ConeConeFrameData g M)

theorem injectiveSubtypeSubalgebraOpens (hM : 0 < M) (h2 : 2 ∣ M) (ht : TrdegCardCondition g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : DerivDerivationVolumeMinorData (T.SubalgebraConeCarrierCarrier N k) (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens M))
    (hP : ∀ j f, P.deriv j f = derivationInProof_9 j f) :
    SmoothChartCondition_2 (T.SubalgebraConeCarrierCarrier N k) (algebraMapSubalgebraOpens (g := g) M) ∧ ∀ a, P.ChartDerivCondition a := by
  obtain ⟨IsAlgClosedRangeCondition⟩ := T.injectiveSubtype hN h k
  obtain ⟨n, -, hn⟩ := T.integerInProof_7 k
  set h₀ : subalgebraOpens g := ∑ σ, (n σ : subalgebraOpens g) * (expInProof_16 M σ).1 with subalgebraOpensExp_2
  have hρ : fractionRingSubalgebraOpens g (T.ρ (T.ch k)) = subalgebraOpens_7 g h₀ := by
    rw [hn, subalgebraOpensExp_2]
    exact algebraMapEqSubalgebraOpens_2 n fun σ => (expInProof_16 M σ).1
  have hh : h₀ ∈ subalgebraSubalgebraOpens g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (expInProof_16 M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (fractionRingSubalgebraOpens g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (fractionRingSubalgebraOpens g)).symm)
    apply T.valueNeZero_68 hN k
    rw [ConeConeFrameData.polynomialMvPolynomial_5, Ideal.Quotient.eq_zero_iff_mem, ← T.hRingHomEqCone, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : SubalgebraOpensCarrier g, x ∈ (algebraMap (T.SubalgebraConeCarrierCarrier N k) (SubalgebraOpensCarrier g)).range ↔
      ∃ (m : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M ∧ x * subalgebraOpens_7 g h₀ ^ m = subalgebraOpens_7 g F := by
    intro x
    rw [← hρ, ← T.subalgebraOpensIff hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.ofRealPosDef.ne'
  let W : Frame g M → T.SubalgebraConeCarrierCarrier N k := fun f => algebraMap ℚ (T.SubalgebraConeCarrierCarrier N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.ConeCarrier N k) (T.SubalgebraConeCarrierCarrier N k)
      (algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k) (T.cone.zMod_22 (T.cone.W (T.hConeEquivFrame.symm f))))
  have hW : ∀ f, algebraMap (T.SubalgebraConeCarrierCarrier N k) (SubalgebraOpensCarrier g) (W f) = subalgebraOpens_7 g (subalgebraOpens_3 M f) := by
    intro f
    have e : algebraMap (T.SubalgebraConeCarrierCarrier N k) (SubalgebraOpensCarrier g) (W f) = algebraMap ℚ (SubalgebraOpensCarrier g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.cone.W (T.hConeEquivFrame.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have hcKImpl : (T.c : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 T.ofRealPosDef.ne'
    rw [e, T.algebraMapIdentity_76, T.hConeEqAlgebraMap, Equiv.apply_symm_apply, algebraMapEqSubalgebraOpens, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ hcKImpl, one_mul]
  have hspanImpl : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.ConeCarrier N k) (T.SubalgebraConeCarrierCarrier N k)))
      (T.idealEqTop_8 hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.ConeCarrier N k) (T.SubalgebraConeCarrierCarrier N k)
        (algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k) (T.cone.zMod_22 (T.cone.W φ))) =
        algebraMap ℚ (T.SubalgebraConeCarrierCarrier N k) (T.c : ℚ) * W (T.hConeEquivFrame φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.finiteTypeInProof_7 N k
  exact IsAlgClosedRangeCondition.injectiveAlgebraMap_21 hM h2 ht hh hh₀ hB W hW hspanImpl P hP

theorem mulPos_6 (hM : 0 < M) (h2 : 2 ∣ M) (ht : TrdegCardCondition g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, SmoothChartCondition_2 (T.ConeCarrier N k) (algebraMapSubalgebraOpens (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.hValuePos_11
  have hR : ∀ k, SmoothChartCondition_2 (T.SubalgebraConeCarrierCarrier (2 * T.N₀) k) (algebraMapSubalgebraOpens (g := g) M) := fun k => by
    obtain ⟨IsAlgClosedRangeCondition⟩ := T.injectiveSubtype hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := IsAlgClosedRangeCondition.derivEqVolume hM h2
    exact (T.injectiveSubtypeSubalgebraOpens hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => existsOfFiniteFaithfulSMulIffAlgebra (R := T.cone.subalgebraInProof_17) T.injectiveAlgebraMap_2
    (T.valueNeZero_68 hN₀ k) (hR k)
  have hprodImpl : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos hprodImpl hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.polynomialMvPolynomial_5 ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.subalgebraInProof_17) * T.polynomialMvPolynomial_5 (2 * T.N₀) k := by
    simp only [ConeConeFrameData.polynomialMvPolynomial_5, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show SmoothChartCondition_2 (localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 _ k)) _
  rw [e]
  exact H k _ hprodImpl (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end ConeConeFrameData

end Arithmetic.AbelianHeights
