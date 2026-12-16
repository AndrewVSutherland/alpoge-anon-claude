import P.ArithmeticHyperbolicity.StalksLocalRings.FormsOn
import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationIdentity
import P.ArithmeticHyperbolicity.StalksLocalRings.FinrankEqN

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : Model k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem powMemChart_8 (Y : Model k K) (b c : Fin (Y.M + 1)) {r : K} (hr : r ∈ Y.chartImpl b) :
    ∃ T : ℕ, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * r ∈ Y.chartImpl c := by
  have hq : Y.x b / Y.x c ∈ Y.chartImpl c := chartMembership Y c b
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    have : (Y.x b / Y.x c) ^ (e + 1) * (Y.x i / Y.x b) = (Y.x b / Y.x c) ^ e * (Y.x i / Y.x c) := by
      rw [pow_succ]
      field_simp
    rw [this]
    exact mul_mem (pow_mem hq e) (chartMembership Y c i)
  | algebraMap r => exact ⟨0, fun e _ => mul_mem (pow_mem hq e) (Subalgebra.algebraMap_mem _ r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨T2Impl, h2⟩ := hy
    exact ⟨max T1 T2Impl, fun e he => by
      rw [mul_add]
      exact add_mem (h1 e (le_of_max_le_left he)) (h2 e (le_of_max_le_right he))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨T2Impl, h2⟩ := hy
    refine ⟨T1 + T2Impl, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    have : (Y.x b / Y.x c) ^ (T1 + T2Impl + m) * (x * y) =
        ((Y.x b / Y.x c) ^ (T1 + m) * x) * ((Y.x b / Y.x c) ^ T2Impl * y) := by ring
    rw [this]
    exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)

private theorem mulMemN {c : Fin (Y.M + 1)} {N : Submodule (Y.chartImpl c) K} {r w : K}
    (hr : r ∈ Y.chartImpl c) (hw : w ∈ N) : r * w ∈ N :=
  N.smul_mem ⟨r, hr⟩ hw

theorem isNoetherianRingChart_3 (Y : Model k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.chartImpl b) := by
  have : Algebra.FiniteType k (Y.chartImpl b) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem submoduleFgSpan (b : Fin (Y.M + 1)) : (submoduleChart_2 Y₀ Y g d (b₀ b) b).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem powMembership_34 (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b,
      ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ submoduleChart_2 Y₀ Y g d (b₀ c) c := by
  intro w hw
  have hq : Y.x b / Y.x c ∈ Y.chartImpl c := chartMembership Y c b
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with hMaxSqrtEqMax
  have hρ : ρ ∈ Y.chartImpl b := hS.boxIdentity_2 b (pow_mem (chartMembership Y₀ (b₀ b) (b₀ c)) d)
  have hgen : ∀ l, aevalInProof_9 Y₀ g d (b₀ b) l = ρ * aevalInProof_9 Y₀ g d (b₀ c) l := by
    intro l
    have h1 := Y₀.x_ne (b₀ b)
    have h2 := Y₀.x_ne (b₀ c)
    simp only [aevalInProof_9, hMaxSqrtEqMax, div_pow]
    field_simp
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨T, hT⟩ := powMemChart_8 Y b c hρ
    refine ⟨T, ?_⟩
    rw [hgen, smul_eq_mul, ← mul_assoc]
    exact mulMemN (hT T le_rfl) (Submodule.subset_span ⟨l, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, ?_⟩
    have : (Y.x b / Y.x c) ^ (e1 + e2) • (x + y) =
        (Y.x b / Y.x c) ^ e2 * ((Y.x b / Y.x c) ^ e1 • x) +
          (Y.x b / Y.x c) ^ e1 * ((Y.x b / Y.x c) ^ e2 • y) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact add_mem (mulMemN (pow_mem hq _) h1) (mulMemN (pow_mem hq _) h2)
  | smul a x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨T, hT⟩ := powMemChart_8 Y b c a.2
    refine ⟨e + T, ?_⟩
    have : (Y.x b / Y.x c) ^ (e + T) • (a • x) =
        ((Y.x b / Y.x c) ^ T * (a : K)) * ((Y.x b / Y.x c) ^ e • x) := by
      simp only [smul_eq_mul, Subalgebra.smul_def]; ring
    rw [this]
    exact mulMemN (hT T le_rfl) he

private theorem existsInductionOnEmpty_5 {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ T, ∀ e, T ≤ e → P i e) : ∃ T, ∀ i ∈ S, ∀ e, T ≤ e → P i e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨T2Impl, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max T1 T2Impl, fun i hi e he => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1 e (le_of_max_le_left he)
    · exact h2 i hi e (le_of_max_le_right he)

private theorem chartLinearMap {ι M : Type} [Finite ι] [AddCommGroup M] {b : Fin (Y.M + 1)}
    [Module (Y.chartImpl b) M] (N : Submodule (Y.chartImpl b) M) (φ : M →ₗ[Y.chartImpl b] (ι → K))
    (hφ : Function.Injective φ) (hN : ∀ w ∈ N, ∀ i, φ w i ∈ Y.chartImpl b) : N.FG := by
  have := isNoetherianRingChart_3 Y b
  let ψ : (ι → Y.chartImpl b) →ₗ[Y.chartImpl b] (ι → K) :=
    LinearMap.pi fun i => Algebra.linearMap (Y.chartImpl b) K ∘ₗ LinearMap.proj i
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp inferInstance).map ψ
  have := isNoetherian_of_fg_of_noetherian _ hfg
  refine Submodule.fg_of_fg_map_injective φ hφ (isNoetherian_submodule.mp this _ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun i => ⟨φ w i, hN w hw i⟩, funext fun i => rfl⟩

private theorem submoduleChartIffChart_2 {b : Fin (Y.M + 1)} {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K} :
    w ∈ submoduleChart Y b J ↔ (∀ a ∈ Y.chartImpl b, w.1 a ∈ Y.chartImpl b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chartImpl b := Iff.rfl

private theorem chartIff_3 {b : Fin (Y.M + 1)} {N : Submodule (Y.chartImpl b) (DerivationCarrier k K)}
    {ω : Module.Dual K (DerivationCarrier k K)} : ω ∈ submoduleChart_3 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.chartImpl b := Iff.rfl

private def chartInProof_8 (Y : Model k K) (b : Fin (Y.M + 1)) :
    DerivationCarrier k K →ₗ[Y.chartImpl b] (Option (Fin (Y.M + 1)) → K) where
  toFun w o := o.elim (w.2 + w.1 (Y.x b) / Y.x b) fun i => w.1 (Y.x i / Y.x b)
  map_add' w w' := by
    funext o
    cases o with
    | none => simp [add_div]; ring
    | some i => simp
  map_smul' a w := by
    funext o
    cases o with
    | none => simp [Subalgebra.smul_def]; ring
    | some i => simp [Subalgebra.smul_def]

private theorem injectiveChart_3 (Y : Model k K) (b : Fin (Y.M + 1)) :
    Function.Injective (chartInProof_8 Y b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ i, w.1 (Y.x i / Y.x b) = 0 := fun i => congrFun hw (some i)
  have hA : Set.EqOn w.1 0 (Y.chartImpl b : Set K) :=
    Derivation.eqOn_adjoin (D1 := w.1) (D2 := 0) (s := Set.range fun i => Y.x i / Y.x b)
      (by rintro _ ⟨i, rfl⟩; simpa using h1 i)
  have hD : w.1 = 0 := by
    have := TensorProductMemKerTheory.isFractionRingChart Y b
    ext y
    obtain ⟨x, t, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.chartImpl b) y
    have hx : w.1 (x : K) = 0 := by simpa using hA x.2
    have ht : w.1 (t : K) = 0 := by simpa using hA t.2
    simp [Derivation.leibniz_div, hx, ht]
  have h2 : w.2 + w.1 (Y.x b) / Y.x b = 0 := congrFun hw none
  rw [hD] at h2
  simp only [Derivation.zero_apply, zero_div, add_zero] at h2
  exact Prod.ext hD h2

theorem submoduleChart_6 (b : Fin (Y.M + 1)) : (submoduleChart_4 Y₀ Y g d b₀ b).FG := by
  refine chartLinearMap _ (chartInProof_8 Y b) (injectiveChart_3 Y b) fun w hw o => ?_
  obtain ⟨hA, -, hE⟩ := submoduleChartIffChart_2.mp hw
  cases o with
  | none => exact hE
  | some i => exact hA _ (chartMembership Y b i)

theorem powMemSubmoduleChart (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ submoduleChart_4 Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ submoduleChart_4 Y₀ Y g d b₀ c := by
  intro w hw
  obtain ⟨hA, hJImpl, hE⟩ := submoduleChartIffChart_2.mp hw
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.chartImpl c := chartMembership Y c b
  have hα : Y.x c / Y.x b ∈ Y.chartImpl b := chartMembership Y b c
  set D := w.1 with denInProof_12
  have matrixMembership_3 : ∀ i ∈ (Finset.univ : Finset (Fin (Y.M + 1))), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) ∈ Y.chartImpl c := by
    intro i _
    have hi := chartMembership Y b i
    obtain ⟨T1, h1⟩ := powMemChart_8 Y b c (mul_mem hi (hA _ hα))
    obtain ⟨T2Impl, h2⟩ := powMemChart_8 Y b c (hA _ hi)
    refine ⟨max T1 T2Impl, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) = (Y.x b / Y.x c) ^ (e + 1) * D (Y.x i / Y.x b) -
        (Y.x b / Y.x c) ^ (e + 2) * ((Y.x i / Y.x b) * D (Y.x c / Y.x b)) := by
      rw [pow_add _ e 1, pow_add _ e 2]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact sub_mem (h2 _ (by omega)) (h1 _ (by omega))
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with hMaxSqrtEqMax
  have hρ : ρ ∈ Y.chartImpl b := hS.boxIdentity_2 b (pow_mem (chartMembership Y₀ (b₀ b) (b₀ c)) d)
  have hLamBound_4 : ρ⁻¹ ∈ Y.chartImpl c := by
    rw [hMaxSqrtEqMax, ← inv_pow, inv_div]
    exact hS.boxIdentity_2 c (pow_mem (chartMembership Y₀ (b₀ c) (b₀ b)) d)
  have hgen : ∀ l, aevalInProof_9 Y₀ g d (b₀ c) l = aevalInProof_9 Y₀ g d (b₀ b) l / ρ := by
    intro l
    have := Y₀.x_ne (b₀ b)
    have := Y₀.x_ne (b₀ c)
    simp only [aevalInProof_9, hMaxSqrtEqMax, div_pow]
    field_simp
  have hPowNeZeroDistinct_2 : ρ ≠ 0 := pow_ne_zero _ (div_ne_zero (Y₀.x_ne _) (Y₀.x_ne _))
  have withBotRecBotCoe : ∀ l ∈ (Finset.univ : Finset (Fin s)), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (aevalInProof_9 Y₀ g d (b₀ c) l) ∈ submoduleChart_2 Y₀ Y g d (b₀ c) c := by
    intro l _
    have hfb : aevalInProof_9 Y₀ g d (b₀ b) l ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b :=
      Submodule.subset_span ⟨l, rfl⟩
    have hfc : aevalInProof_9 Y₀ g d (b₀ c) l ∈ submoduleChart_2 Y₀ Y g d (b₀ c) c :=
      Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨e1, he1⟩ := powMembership_34 hS b c _ (hJImpl _ hfb)
    obtain ⟨T, hT⟩ := powMemChart_8 Y b c (hA _ hρ)
    refine ⟨max e1 T, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (aevalInProof_9 Y₀ g d (b₀ c) l) =
        ρ⁻¹ * ((Y.x b / Y.x c) ^ (e - e1) *
          ((Y.x b / Y.x c) ^ e1 • D (aevalInProof_9 Y₀ g d (b₀ b) l))) -
        ((Y.x b / Y.x c) ^ e * D ρ * ρ⁻¹) * aevalInProof_9 Y₀ g d (b₀ c) l := by
      rw [smul_eq_mul, ← mul_assoc ((Y.x b / Y.x c) ^ (e - e1)), ← pow_add,
        Nat.sub_add_cancel (le_of_max_le_left he), hgen, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [this]
    exact sub_mem (mulMemN hLamBound_4 (mulMemN (pow_mem hq _) he1))
      (mulMemN (mul_mem (hT e (le_of_max_le_right he)) hLamBound_4) hfc)
  have haveIFinite : ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) ∈ Y.chartImpl c := by
    obtain ⟨T1, h1⟩ := powMemChart_8 Y b c hE
    obtain ⟨T2Impl, h2⟩ := powMemChart_8 Y b c (hA _ hα)
    refine ⟨max T1 T2Impl, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) =
        (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x b) / Y.x b) +
          (Y.x b / Y.x c) ^ (e + 1) * D (Y.x c / Y.x b) := by
      rw [pow_add _ e 1]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact add_mem (h1 _ (le_of_max_le_left he)) (h2 _ (by omega))
  obtain ⟨subalgebraExpSym, sumCondition_5⟩ := existsInductionOnEmpty_5 _ _ matrixMembership_3
  obtain ⟨IsAlgClosedRangeCondition, hTB⟩ := existsInductionOnEmpty_5 _ _ withBotRecBotCoe
  obtain ⟨DifferentiableOnBallCondition_2, hTsubC⟩ := haveIFinite
  obtain ⟨E, hEAImpl, algebraMapInProof_155, hECImpl⟩ : ∃ E, subalgebraExpSym ≤ E ∧ IsAlgClosedRangeCondition ≤ E ∧ DifferentiableOnBallCondition_2 ≤ E :=
    ⟨max subalgebraExpSym (max IsAlgClosedRangeCondition DifferentiableOnBallCondition_2), by omega, by omega, by omega⟩
  have hasCompactSupportInProof_5 : ∀ a ∈ Y.chartImpl c, (Y.x b / Y.x c) ^ E * D a ∈ Y.chartImpl c := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact sumCondition_5 i (Finset.mem_univ _) E hEAImpl
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : (Y.x b / Y.x c) ^ E * D (x * y) =
          x * ((Y.x b / Y.x c) ^ E * D y) + y * ((Y.x b / Y.x c) ^ E * D x) := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have hJcImpl : ∀ h ∈ submoduleChart_2 Y₀ Y g d (b₀ c) c,
      (Y.x b / Y.x c) ^ E * D h ∈ submoduleChart_2 Y₀ Y g d (b₀ c) c := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact hTB l (Finset.mem_univ _) E algebraMapInProof_155
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx' hx =>
      have : (Y.x b / Y.x c) ^ E * D (r • x) =
          (r : K) * ((Y.x b / Y.x c) ^ E * D x) + ((Y.x b / Y.x c) ^ E * D r) * x := by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mulMemN r.2 hx) (mulMemN (hasCompactSupportInProof_5 _ r.2) hx')
  refine ⟨E, submoduleChartIffChart_2.mpr ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩⟩
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using hasCompactSupportInProof_5 a ha
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using hJcImpl h hh
  · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, ← mul_add]
    exact hTsubC E hECImpl

theorem formsOnInProof [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) :
    (formsOnImpl Y₀ Y g d b₀ b).FG := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.chartImpl b)
  obtain ⟨z, a, l, hloc⟩ := hS.powerSeriesEqMvPolynomial b ⟨m, hm.isPrime⟩ hm
  obtain ⟨D, v, -, -, -, -, ht, -⟩ :=
    derivationIdentity_29 hS.trdeg hloc
  choose t ht0Impl ht using ht
  have htne : ∀ j, (t j : K) ≠ 0 := fun j h => ht0Impl j (by
    rw [show t j = 0 from Subtype.ext h]
    exact Submodule.zero_mem _)
  let φ : Module.Dual K (DerivationCarrier k K) →ₗ[Y.chartImpl b] (Fin (n + 1) → K) :=
    { toFun := fun ω j => ω ((t j : K) • v j)
      map_add' := fun ω ω' => by funext j; simp [mul_add]
      map_smul' := fun r ω => by funext j; simp [Subalgebra.smul_def, mul_left_comm] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    refine v.ext fun j => ?_
    have h := congrFun hω j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, Pi.zero_apply] at h
    simpa [htne j] using h
  exact chartLinearMap _ φ hφ fun ω hω j => (chartIff_3.mp hω) _ (ht j)

theorem powMemFormsOn (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ ω ∈ formsOnImpl Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • ω ∈ formsOnImpl Y₀ Y g d b₀ c := by
  intro ω hω
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.chartImpl c := chartMembership Y c b
  have key : ∀ w ∈ submoduleChart_4 Y₀ Y g d b₀ c,
      ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * ω w ∈ Y.chartImpl c := by
    intro w hw
    obtain ⟨e1, he1⟩ := powMemSubmoduleChart hS c b w hw
    have ha : (Y.x c / Y.x b) ^ e1 * ω w ∈ Y.chartImpl b := by
      simpa [map_smul] using (chartIff_3.mp hω) _ he1
    obtain ⟨T, hT⟩ := powMemChart_8 Y b c ha
    refine ⟨T, fun e he => ?_⟩
    have h := hT (e + e1) (by omega)
    have : (Y.x b / Y.x c) ^ (e + e1) * ((Y.x c / Y.x b) ^ e1 * ω w) =
        (Y.x b / Y.x c) ^ e * ω w := by
      rw [pow_add, mul_assoc, ← mul_assoc ((Y.x b / Y.x c) ^ e1), ← mul_pow,
        div_mul_div_cancel₀ hc, div_self hb, one_pow, one_mul]
    rwa [this] at h
  obtain ⟨G, hG⟩ := submoduleChart_6 (Y₀ := Y₀) (g := g) (d := d) (b₀ := b₀) c
  obtain ⟨T, hT⟩ := existsInductionOnEmpty_5 G
    (fun w e => (Y.x b / Y.x c) ^ e * ω w ∈ Y.chartImpl c)
    fun w hw => key w (hG ▸ Submodule.subset_span hw)
  refine ⟨T, chartIff_3.mpr fun w hw => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT x hx T le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem r.2 hx

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
