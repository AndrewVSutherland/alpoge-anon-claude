import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

private lemma phaseEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseInProof s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseInProof]

private def preimageInjective_2 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma preimageInjectiveIdentity {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : preimageInjective_2 f c (J.map f) = c J := by
  simp [preimageInjective_2, Finset.preimage_map]

private lemma preimageInjectiveEqZero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hJImpl : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : preimageInjective_2 f c J = 0 := by
  unfold preimageInjective_2
  split_ifs with h
  · exact absurd ⟨_, h⟩ hJImpl
  · rfl

private lemma valueIdentity_29 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : valueImpl s (preimageInjective_2 f c) = valueImpl (s ∘ f) c := by
  unfold valueImpl
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, preimageInjectiveIdentity,
      phaseEqProd_2, Finset.prod_map, Function.comp_apply]
  · intro J _ hJImpl
    rw [preimageInjectiveEqZero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hJImpl (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma preimageInjective {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : ExpCardCondition ℓ c B) : ExpCardCondition ℓ (preimageInjective_2 f c) B := by
  intro J
  by_cases hJImpl : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hJImpl
    rw [preimageInjectiveIdentity, Finset.card_map]
    exact h J₀
  · rw [preimageInjectiveEqZero f c J hJImpl]
    simpa using hB

private lemma expExpLeExp_2 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : NumberFieldLiftValueHouseData s Λ) (hΛ : Λ ≤ Λ') :
    NumberFieldLiftValueHouseData s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.isOpenMemTarget x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma ringOfIntegersCoeEqAlgebraMapEq {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma addIdentity_577 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def houseInProof_2 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma houseNeU {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (houseInProof_2 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - houseInProof_2 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [addIdentity_577, ringOfIntegersCoeEqAlgebraMapEq] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((houseInProof_2 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - houseInProof_2 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [houseInProof_2] at habs hh
  push_cast at habs hh
  linarith

private lemma houseHouseNonneg {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(houseInProof_2 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold houseInProof_2
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma houseBound_22 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (houseInProof_2 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((houseInProof_2 K x : ℤ) : F)
  rw [house_intCast] at h
  have := houseHouseNonneg K x
  rw [addIdentity_577]
  push_cast at h
  linarith

private lemma addLeMul_30 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  unfold cfInProof
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma finrankBound_31 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma oneBound_57 (F : Type) [Field F] [NumberField F] :
    1 ≤ logInProof_4 F := by
  have hl := valueNonneg_11 F
  have hn := finrankBound_31 F
  have h6Impl : (6 : ℝ) ≤ 3 * finrankExp F := by
    unfold finrankExp
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logInProof_4
  linarith [Real.log_le_log (by norm_num) h6Impl]

private lemma finrankLeExp_6 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logInProof_4 F) ∧
      finrankExp F ≤ Real.exp (logInProof_4 F) := by
  have hl := valueNonneg_11 F
  have hn := finrankBound_31 F
  have hc : 0 < finrankExp F := by unfold finrankExp; positivity
  have he : Real.exp (logInProof_4 F) = 3 * finrankExp F * Real.exp (cfInProof F) := by
    unfold logInProof_4
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hcnImpl : (finrank ℚ F : ℝ) ≤ finrankExp F := by
    unfold finrankExp
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma logLeIndicatorIdentity (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ indicatorIdentity_2 F := by
  have hn := finrankBound_31 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold indicatorIdentity_2
  push_cast
  nlinarith

private lemma indicatorIdentityLeExp (F : Type) [Field F] [NumberField F] :
    8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F ≤
      Real.exp (10 * indicatorIdentity_2 F * logInProof_4 F) := by
  obtain ⟨hn, hc⟩ := finrankLeExp_6 F
  have hD := oneBound_57 F
  have hd : (2 : ℝ) ≤ indicatorIdentity_2 F := by
    have : 2 ≤ indicatorIdentity_2 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h8Impl : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hdd : (indicatorIdentity_2 F : ℝ) ≤ Real.exp (indicatorIdentity_2 F * logInProof_4 F) := by
    have := Real.add_one_le_exp ((indicatorIdentity_2 F : ℝ) * logInProof_4 F)
    nlinarith
  calc 8 * (indicatorIdentity_2 F : ℝ) * finrank ℚ F * finrankExp F
      ≤ Real.exp 7 * Real.exp (indicatorIdentity_2 F * logInProof_4 F) * Real.exp (logInProof_4 F) *
          Real.exp (logInProof_4 F) := by
        gcongr
        unfold finrankExp
        have := valueNonneg_11 F
        positivity
    _ = Real.exp (7 + indicatorIdentity_2 F * logInProof_4 F + logInProof_4 F + logInProof_4 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * indicatorIdentity_2 F * logInProof_4 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma addLeLam_2 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6Impl : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h8Impl : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9Impl : d ^ 2 * L = d * (d * L) := by ring
  have h10Impl : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h11Impl : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem indicatorIdentityLeAddLeft : ArithmeticAllDegreesFormCondition_24 := by
  intro hNS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hHouse_21⟩ := hNS F
  have hd2Impl : 2 ≤ indicatorIdentity_2 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ indicatorIdentity_2 F := by exact_mod_cast hd2Impl
  have hD := oneBound_57 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logInProof_4 F + Real.log ((K : ℝ) + 1) with hL
  have hL1Impl : 1 ≤ L := by linarith
  obtain ⟨oneLeNorm, hTuple, hHouse_14, hHouse_19, hHouse_20, hHouse_22, hHouse_24, hHouse_18⟩ :=
    addLeLam_2 (d := (indicatorIdentity_2 F : ℝ)) (D := logInProof_4 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * indicatorIdentity_2 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hExpEqCeilLtAddOne_3 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hbig : Real.exp 1 * Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F) := Real.one_le_exp (by positivity)
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ hbig
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hbig
    have hZModEqLinearCombination : 2 ≤ Real.exp 1 * Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F) := by
      have := mul_le_mul he2Impl hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right hZModEqLinearCombination (by linarith)
  have hToNatIdentity : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hFieldTermLeMul : 8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F ≤ (g : ℝ) := by
    refine (indicatorIdentityLeExp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, finrankInProof_23⟩ := hCF F g hFieldTermLeMul
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hExpEqExpLog_3 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hLogEqLeTrans : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hExpEqExpLeExp_3 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => houseInProof_2 K (s₀ i)
  let s' : Fin (r₀ + (indicatorIdentity_2 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (houseInProof_2 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (indicatorIdentity_2 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (indicatorIdentity_2 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (indicatorIdentity_2 F + 1) ↪ Fin (r₀ + (indicatorIdentity_2 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (indicatorIdentity_2 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have hCastAddIdentity : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hNatAddEqHouse : s' (Fin.natAdd (r₀ + (indicatorIdentity_2 F + 1)) 0) = θ + (houseInProof_2 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hIcoMembership : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hAddLeFoldl : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := addLeMul_30 hx hX1 hK1 hbig
    linarith
  have logMax_18 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hExpEqExpLog_3]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (houseBound_22 K (s₀ i)).trans (hAddLeFoldl _ (hs₀ i))
      · rw [hCastAddIdentity j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact (houseBound_22 K θ).trans (hAddLeFoldl _ hIcoMembership)
  set Λ₁ : ℝ := 10 ^ 5 * (indicatorIdentity_2 F : ℝ) ^ 2 * L with cardInProof_133
  have hr' : ((r₀ + (indicatorIdentity_2 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * indicatorIdentity_2 F := by
    have : r₀ + (indicatorIdentity_2 F + 1) + 1 ≤ 9 * indicatorIdentity_2 F := by omega
    exact_mod_cast this
  have hMulBound_27 : ℓ * ((r₀ + (indicatorIdentity_2 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (indicatorIdentity_2 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (indicatorIdentity_2 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * indicatorIdentity_2 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, cardInProof_133]; exact hHouse_20
  have hHouse_9 : NumberFieldLiftValueHouseData s₀ Λ₁ := expExpLeExp_2 hHouse_21 (by rw [cardInProof_133]; exact hHouse_22)
  have hSysIdentity : NumberFieldLiftValueHouseData s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hHouse_9 (fun i => hs'₀ i) hLogEqLeTrans hMulBound_27
      (fun i => by
        rw [hExpEqExpLog_3]
        have := houseHouseNonneg K (s₀ i)
        have := hAddLeFoldl _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      logMax_18
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (indicatorIdentity_2 F : ℝ) ^ 2 * L := by rw [cardInProof_133]; exact hHouse_24
  have hG : (0 : ℝ) < (2 * g) ^ indicatorIdentity_2 F * g := by positivity
  refine ⟨r₀ + (indicatorIdentity_2 F + 1) + 1, s', Fin.natAdd (r₀ + (indicatorIdentity_2 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), houseInProof_2 K θ, ℓ, ?_, ?_, hNatAddEqHouse, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact houseNeU K (s₀ i) u hu
      · rw [hCastAddIdentity j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact houseNeU K θ u hu
  · refine ⟨expExpLeExp_2 hSysIdentity hΛ, logMax_18, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := logLeIndicatorIdentity F
      have hb0Impl : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (indicatorIdentity_2 F : ℝ) ^ 2 := by gcongr
      unfold expLog
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => preimageInjective_2 e₁ (c i), (2 * g) ^ indicatorIdentity_2 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => valueImpl s' (preimageInjective_2 e₁ (c i))) = fun i => valueImpl t (c i) :=
          funext fun i => by rw [valueIdentity_29, show s' ∘ e₁ = t from funext hCastAddIdentity]
        rw [this]
        exact hframe
      · exact preimageInjective e₁ (by positivity) (finrankInProof_23 i)

theorem arithmeticAllDegreesForm_22 : ArithmeticAllDegreesFormCondition_24 := indicatorIdentityLeAddLeft

end Arithmetic.AllDegreesForm
