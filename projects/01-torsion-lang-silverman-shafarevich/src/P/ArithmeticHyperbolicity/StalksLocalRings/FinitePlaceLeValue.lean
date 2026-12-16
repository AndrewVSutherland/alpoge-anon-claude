import P.ArithmeticHyperbolicity.StalksLocalRings.PowMemFormsOn

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Filter

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : Model k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem submoduleChartIffChart_3 {b : Fin (Y.M + 1)} {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K} :
    w ∈ submoduleChart Y b J ↔ (∀ a ∈ Y.chartImpl b, w.1 a ∈ Y.chartImpl b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chartImpl b :=
  Iff.rfl

theorem chartIff_2 {b : Fin (Y.M + 1)} {N : Submodule (Y.chartImpl b) (DerivationCarrier k K)}
    {ω : Module.Dual K (DerivationCarrier k K)} : ω ∈ submoduleChart_3 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.chartImpl b :=
  Iff.rfl

theorem mulIdentity_1568 (c : K) (w : DerivationCarrier k K) (y : K) : arithmeticHyperbolic_3 (c • w) y = c * arithmeticHyperbolic_3 w y := by
  simp only [arithmeticHyperbolic_3, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  ring

theorem submoduleIdentity_209 {W : Type} [AddCommGroup W] [Module K W] (Y : Model k K) (b : Fin (Y.M + 1))
    (E t : ℕ) {R : ℕ} (f : Fin R → W) :
    Submodule.span (Y.chartImpl b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i) =
      Submodule.span (Y.chartImpl b) (Set.range fun j : Fin (R * (Y.M + 1)) =>
        (Y.x b ^ (E + t))⁻¹ •
          (Y.x (finProdFinEquiv.symm j).2 ^ t • f (finProdFinEquiv.symm j).1)) := by
  have hb := Y.x_ne b
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i, b), ?_⟩
    simp only [Equiv.symm_apply_apply, smul_smul]
    congr 1
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : (Y.x (finProdFinEquiv.symm j).2 / Y.x b) ^ t ∈ Y.chartImpl b :=
      pow_mem (chartMembership Y b _) t
    have := Submodule.smul_mem (Submodule.span (Y.chartImpl b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i))
      (⟨_, hmem⟩ : Y.chartImpl b) (Submodule.subset_span ⟨(finProdFinEquiv.symm j).1, rfl⟩)
    rw [SetLike.mem_coe]
    convert this using 1
    rw [Subalgebra.smul_def]
    simp only [smul_smul]
    congr 1
    rw [div_pow, pow_add, mul_inv, div_eq_mul_inv]
    ring

theorem submoduleChartMembership_3 (b : Fin (Y.M + 1)) (J : Submodule (Y.chartImpl b) K) :
    ((0, 1) : DerivationCarrier k K) ∈ submoduleChart Y b J := by
  refine submoduleChartIffChart_3.2 ⟨fun a _ => ?_, fun h _ => ?_, ?_⟩
  · simp
  · simp
  · simp

theorem chartMembership_12 {b : Fin (Y.M + 1)} {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K}
    (hw : w ∈ submoduleChart Y b J) (l : Fin (Y.M + 1)) : arithmeticHyperbolic_3 w (Y.x l) / Y.x b ∈ Y.chartImpl b := by
  obtain ⟨h1, -, h3⟩ := submoduleChartIffChart_3.1 hw
  have hb := Y.x_ne b
  have key : w.1 (Y.x l) = w.1 (Y.x l / Y.x b * Y.x b) := by rw [div_mul_cancel₀ _ hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at key
  have : arithmeticHyperbolic_3 w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [arithmeticHyperbolic_3, key]
    field_simp
    ring
  rw [this]
  exact add_mem (h1 _ (chartMembership Y b l)) (mul_mem (chartMembership Y b l) h3)

theorem hMemChart (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) {h : K}
    (hh : h ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b) : h ∈ Y.chartImpl b := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact aevalMemChart_2 hS.homogeneous (hS.boxIdentity_2 b) l
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hx

theorem mulMemJ_3 {b : Fin (Y.M + 1)} {J : Submodule (Y.chartImpl b) K} {a h : K}
    (ha : a ∈ Y.chartImpl b) (hh : h ∈ J) : a * h ∈ J := by
  simpa [Subalgebra.smul_def] using J.smul_mem ⟨a, ha⟩ hh

theorem powIdentity_741 (D : Derivation k K K) {y : K} (hy : y ≠ 0) (m : ℕ) :
    D (y ^ m) = (m : K) * y ^ m * (D y / y) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem powMemJ_4 {b : Fin (Y.M + 1)} {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K} {E : ℕ}
    (hw : (Y.x b ^ E)⁻¹ • w ∈ submoduleChart Y b J) {h : K} (hh : h ∈ J) (D : ℕ) :
    (w.1 (h * Y.x b ^ D) + (D : K) * w.2 * (h * Y.x b ^ D)) / Y.x b ^ (E + D) ∈ J := by
  obtain ⟨-, h2, h3⟩ := submoduleChartIffChart_3.1 hw
  have hb := Y.x_ne b
  have hmem := add_mem (h2 h hh) (nsmul_mem (mulMemJ_3 h3 hh) D)
  convert hmem using 1
  rw [nsmul_eq_mul, Derivation.leibniz, powIdentity_741 _ hb]
  simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem aevalIdentity_533 {N : ℕ} (x : Fin N → K) (D : Derivation k K K) (F : MvPolynomial (Fin N) k) :
    D (aeval x F) = ∑ j, aeval x (pderiv j F) * D (x j) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hs : ∀ j, aeval x (pderiv j (p * X i)) =
        aeval x (pderiv j p) * x i + if j = i then aeval x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hji : j = i
      · subst hji
        simp
        ring
      · simp [hji, Ne.symm hji, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp_rw [hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem aevalIdentity_446 {N : ℕ} (x : Fin N → K) (w : DerivationCarrier k K) {F : MvPolynomial (Fin N) k}
    {D : ℕ} (hF : F.IsHomogeneous D) :
    ∑ j, arithmeticHyperbolic_3 w (x j) * aeval x (pderiv j F) = w.1 (aeval x F) + (D : K) * w.2 * aeval x F := by
  have he := congrArg (aeval x) hF.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at he
  rw [aevalIdentity_533, show (D : K) * w.2 * aeval x F = w.2 * ((D : K) * aeval x F) by ring, ← he,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [arithmeticHyperbolic_3]
  ring

theorem mvPolynomialEqPow_21 (hF : ModelSubmoduleCondition_3) (Y : Model k K) (e : ℕ) {w : K}
    (hw : ∀ b, w / Y.x b ^ e ∈ Y.chartImpl b) :
    ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k, F.IsHomogeneous (e + t) ∧
      aeval Y.x F = Y.x c ^ t * w := by
  have := hF k K Y 1 0 e (fun _ => 1) w fun b => by
    have hm := Submodule.smul_mem (Submodule.span (Y.chartImpl b) (Set.range fun _ : Fin 1 =>
      (1 : K) / Y.x b ^ 0)) (⟨_, hw b⟩ : Y.chartImpl b) (Submodule.subset_span ⟨0, rfl⟩)
    convert hm using 1
    simp [Subalgebra.smul_def]
  filter_upwards [this] with t ht c
  obtain ⟨A, hA, hAx⟩ := ht c
  exact ⟨A 0, hA 0, by simpa using hAx.symm⟩

theorem isHomogeneousInProof_92 {N : ℕ} {F : MvPolynomial (Fin N) k} {a c : ℕ} (h : a = c)
    (hF : F.IsHomogeneous a) : F.IsHomogeneous c :=
  h ▸ hF

theorem finitePlaceLeValue [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (hT : ModelSubmoduleCondition_6)
    (hF : ModelSubmoduleCondition_3) : Nonempty (ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) := by
  classical
  obtain ⟨R, E1Impl, ν, hν⟩ := hT k K (DerivationCarrier k K) Y (fun b => submoduleChart_4 Y₀ Y g d b₀ b)
    (fun b => submoduleChart_6 b) (powMemSubmoduleChart hS)
  obtain ⟨P, E2, ω, hω⟩ := hT k K (Module.Dual K (DerivationCarrier k K)) Y
    (fun b => formsOnImpl Y₀ Y g d b₀ b) (fun b => formsOnInProof hS b) (powMemFormsOn hS)
  obtain ⟨S, E3, β, hβ⟩ := hT k K K Y (fun b => submoduleChart_2 Y₀ Y g d (b₀ b) b)
    (fun b => submoduleFgSpan b) (powMembership_34 hS)
  have hSubmoduleChartIdentity_3 : ∀ b i, (Y.x b ^ E1Impl)⁻¹ • ν i ∈ submoduleChart_4 Y₀ Y g d b₀ b := fun b i => by
    rw [hν b]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hFormsOnIdentity_2 : ∀ b a, (Y.x b ^ E2)⁻¹ • ω a ∈ formsOnImpl Y₀ Y g d b₀ b := fun b a => by
    rw [hω b]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hMulBound_34 : ∀ b l, (Y.x b ^ E3)⁻¹ • β l ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b := fun b l => by
    rw [hβ b]
    exact Submodule.subset_span ⟨l, rfl⟩
  have cardInProof_127 : ∀ i l b, arithmeticHyperbolic_3 (ν i) (Y.x l) / Y.x b ^ (E1Impl + 1) ∈ Y.chartImpl b := fun i l b => by
    have := chartMembership_12 (hSubmoduleChartIdentity_3 b i) l
    rw [mulIdentity_1568] at this
    convert this using 1
    have := Y.x_ne b
    rw [pow_succ]
    field_simp
  have hPolynomialEqZero_3 : ∀ i a b, ω a (ν i) / Y.x b ^ (E1Impl + E2) ∈ Y.chartImpl b := fun i a b => by
    have := (chartIff_2.1 (hFormsOnIdentity_2 b a)) _ (hSubmoduleChartIdentity_3 b i)
    convert this using 1
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have := Y.x_ne b
    rw [pow_add]
    field_simp
  have huc : ∀ a b, ω a (0, 1) / Y.x b ^ E2 ∈ Y.chartImpl b := fun a b => by
    have := (chartIff_2.1 (hFormsOnIdentity_2 b a)) _ (submoduleChartMembership_3 b _)
    convert this using 1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hCStrictBound : ∀ l b, β l / Y.x b ^ E3 ∈ Y.chartImpl b := fun l b => by
    have := hMemChart hS b (hMulBound_34 b l)
    rwa [smul_eq_mul, inv_mul_eq_div] at this
  have hu : ∀ a, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E2 + t) ∧ aeval Y.x F = Y.x c ^ t * ω a (0, 1) :=
    fun a => mvPolynomialEqPow_21 hF Y E2 (huc a)
  have hB : ∀ l, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E3 + t) ∧ aeval Y.x F = Y.x c ^ t * β l :=
    fun l => mvPolynomialEqPow_21 hF Y E3 (hCStrictBound l)
  obtain ⟨t, ht1Impl, hut, hBt⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_all.2 hu).and (eventually_all.2 hB))).exists
  choose U hMem_28 hSizeNonneg using hut
  choose FInProof coeffInProof_57 hOneBound_30 using hBt
  let valuationSubringInProof_3 : Fin R → Fin S → Fin (Y.M + 1) → K := fun i l c' =>
    (ν i).1 (Y.x c' ^ t * β l) + ((E3 + t : ℕ) : K) * (ν i).2 * (Y.x c' ^ t * β l)
  have hwk : ∀ i l c' b, valuationSubringInProof_3 i l c' / Y.x b ^ (E3 + (E1Impl + t)) ∈
      Submodule.span (Y.chartImpl b) (Set.range fun l' => β l' / Y.x b ^ E3) := fun i l c' b => by
    have hh : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ E3)⁻¹ • β l) ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b :=
      mulMemJ_3 (pow_mem (chartMembership Y b c') t) (hMulBound_34 b l)
    have := powMemJ_4 (hSubmoduleChartIdentity_3 b i) hh (E3 + t)
    have e1 : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ E3)⁻¹ • β l) * Y.x b ^ (E3 + t) =
        Y.x c' ^ t * β l := by
      have := Y.x_ne b
      rw [smul_eq_mul, div_pow, pow_add]
      field_simp
    rw [e1, show E1Impl + (E3 + t) = E3 + (E1Impl + t) by omega, hβ b] at this
    have hsetImpl : (Set.range fun l' => β l' / Y.x b ^ E3) =
        Set.range fun l' => (Y.x b ^ E3)⁻¹ • β l' := by
      congr 1
      funext l'
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [hsetImpl]
    exact this
  have hK : ∀ i l c', ∀ᶠ T in atTop, ∀ c, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
      (∀ l', (A l').IsHomogeneous (E1Impl + t + T)) ∧
        Y.x c ^ T * valuationSubringInProof_3 i l c' = ∑ l', aeval Y.x (A l') * β l' :=
    fun i l c' => hF k K Y S E3 (E1Impl + t) β (valuationSubringInProof_3 i l c') (hwk i l c')
  have hσ : ∀ i l, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E1Impl + 1 + (T + t)) ∧
        aeval Y.x F = Y.x c ^ (T + t) * arithmeticHyperbolic_3 (ν i) (Y.x l) :=
    fun i l => (tendsto_add_atTop_nat t).eventually (mvPolynomialEqPow_21 hF Y (E1Impl + 1) (cardInProof_127 i l))
  have hθ : ∀ i a, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E1Impl + E2 + (T + t)) ∧ aeval Y.x F = Y.x c ^ (T + t) * ω a (ν i) :=
    fun i a => (tendsto_add_atTop_nat t).eventually (mvPolynomialEqPow_21 hF Y (E1Impl + E2) (hPolynomialEqZero_3 i a))
  obtain ⟨T, cardInProof_130, expInProof_156, hOneLeMul_2⟩ := ((eventually_all.2 fun i => eventually_all.2 (hσ i)).and
    ((eventually_all.2 fun i => eventually_all.2 (hθ i)).and
      (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 (hK i l)))).exists
  choose subringMvPolynomial finProdFinEquivInProof_10 finProdFinEquivInProof_9 using cardInProof_130
  choose intermediateFieldInProof intermediateFieldInProof_133 intermediateFieldInProof_135 using expInProof_156
  choose Af finProdFinEquivInProof_13 finProdFinEquivInProof_11 using hOneLeMul_2
  have hkv : ∀ i m c' c, aeval Y.x (∑ jjImpl, subringMvPolynomial i jjImpl c * pderiv jjImpl (FInProof m c')) =
      Y.x c ^ t * ∑ l'', aeval Y.x (Af i m c' c l'') * β l'' := by
    intro i m c' c
    rw [map_sum]
    simp_rw [map_mul, finProdFinEquivInProof_9, mul_assoc, ← Finset.mul_sum]
    rw [aevalIdentity_446 Y.x (ν i) (coeffInProof_57 m c'), hOneBound_30, ← finProdFinEquivInProof_11 i m c' c]
    simp only [valuationSubringInProof_3]
    ring
  refine ⟨{
    R := R * (Y.M + 1), P := P * (Y.M + 1), S := S * (Y.M + 1)
    e := E1Impl + (T + t) + 1, kf := E2 + (t - 1), eB := E3 + t
    ν := fun j => Y.x (finProdFinEquiv.symm j).2 ^ (T + t) • ν (finProdFinEquiv.symm j).1
    ω := fun a => Y.x (finProdFinEquiv.symm a).2 ^ t • ω (finProdFinEquiv.symm a).1
    β := fun l => Y.x (finProdFinEquiv.symm l).2 ^ t • β (finProdFinEquiv.symm l).1
    σ := fun j l => subringMvPolynomial (finProdFinEquiv.symm j).1 l (finProdFinEquiv.symm j).2
    θ := fun j a => X (finProdFinEquiv.symm a).2 ^ t *
      intermediateFieldInProof (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).2
    u := fun a => U (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    B := fun l => FInProof (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    oneBound_16 := by omega
    hOneLeEB := by omega
    isHomogeneousInProof_13 := fun j l => isHomogeneousInProof_92 (by omega) (finProdFinEquivInProof_10 _ _ _)
    isHomogeneousInProof_23 := fun j a => isHomogeneousInProof_92 (by omega) ((isHomogeneous_X_pow _ t).mul (intermediateFieldInProof_133 _ _ _))
    isHomogeneousInProof_19 := fun a => isHomogeneousInProof_92 (by omega) (hMem_28 _ _)
    isHomogeneousInProof_17 := fun l => coeffInProof_57 _ _
    hAevalIdentity := fun j l => by rw [finProdFinEquivInProof_9, mulIdentity_1568]
    hAevalIdentity_2 := fun j a => by
      simp only [map_mul, map_pow, aeval_X, intermediateFieldInProof_135, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    mulEqOne_37 := fun a => by simp only [hSizeNonneg, LinearMap.smul_apply, smul_eq_mul]
    hAevalIdentity_3 := fun l => by rw [hOneBound_30, smul_eq_mul]
    hSubmoduleChartIdentity_2 := fun b => (hν b).trans (by
      rw [Nat.add_sub_cancel]; exact submoduleIdentity_209 Y b E1Impl (T + t) ν)
    hFormsOnIdentity := fun b => (hω b).trans (by
      rw [show E2 + (t - 1) + 1 = E2 + t by omega]; exact submoduleIdentity_209 Y b E2 t ω)
    hSubmoduleChartIdentity := fun b => (hβ b).trans (submoduleIdentity_209 Y b E3 t β)
    comapBound := fun j l => ?_ }⟩
  refine ⟨fun l' => if (finProdFinEquiv.symm l').2 = (finProdFinEquiv.symm j).2 then
      Af (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
        (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l').1 else 0, fun l' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact isHomogeneousInProof_92 (by omega) (finProdFinEquivInProof_13 _ _ _ _ _)
    · exact isHomogeneous_zero _ _ _
  · rw [hkv, map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul, apply_ite (aeval Y.x), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hOneBound_30]
    ring

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
