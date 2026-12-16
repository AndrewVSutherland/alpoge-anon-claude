import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open NumberField modularFormCard

private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m

private theorem updateEqSum_2 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sumBound_71 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem inlInrIdentity_9 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : inlInr_4 w w' (.inl α) (.inl l) = w α l := rfl

private theorem inlInrEqZero_2 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : inlInr_4 w w' (.inl α) (.inr l) = 0 := rfl

private theorem inlInrEqZero {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : inlInr_4 w w' (.inr α) (.inl l) = 0 := rfl

private theorem inlInrIdentity_10 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : inlInr_4 w w' (.inr α) (.inr l) = w' α l := rfl

private theorem matrixEqPhase_2 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : NumberFieldMatrixUnitHouseData s m ℓ H T) (I : NumberFieldFinrankCondition_17 Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, matrixInProof_292 Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * phaseInProof_6 s Φ.g I.1 c := by
  simp only [matrixInProof_292, phaseInProof_6, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
theorem sizeInProof_13 : CardConditionHeightTransferCondition_5 := by
  intro cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj C iC fractionRing_15 ω z o c D hNCImpl hz ho hD hc hS
  have hSigma : 100 ≤ L.U := hL.arithmeticAllDegreesFormLe.1
  have hn : 0 < n := hL.arithmeticAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U :=
    le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extInProof : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealInProof_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hnPImpl : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have hPowEqLeMulOfPosRight_4 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have h10Impl : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (CardCarrier_2 (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (cardLePow_22 (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have hrUImpl_2 : G.r + 1 ≤ L.U := by omega
  have hrUImpl : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUImpl_2
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extInProof (by norm_num)
  have hPowEqBy_125 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ extInProof (by norm_num)
  have hPowEqBy_104 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ extInProof (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have realInProof_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hJ0Impl : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set grImpl : Finset (Fin G.r) → ℝ := submoduleIdentity L.J (G.ℓ + 4 * L.x) with submoduleIdentity_276
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ grImpl I ∧ grImpl I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.x * L.U :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : grImpl I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [submoduleIdentity_276, submoduleIdentity]; ring
    rw [he]
    constructor <;> nlinarith
  have hMulEqBy_78 : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : NumberFieldFinrankCondition_17 Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.idealMvPowerSeries := inlInr_4 (matrixInProof_292 Φ) fun _ : Unit => ω
    with hW
  set zzImpl : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim grImpl z with hzzImpl
  have hbig : ∀ l, L.x ≤ zzImpl l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ grImpl I
      linarith
    · exact hz b
  have hCardEqBy_93 : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : NumberFieldFinrankCondition_17 Φ => Φ.rank I.1) + 1
  have hM : ∀ I : NumberFieldFinrankCondition_17 Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : NumberFieldFinrankCondition_17 Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : NumberFieldFinrankCondition_17 Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (NumberFieldFinrankCondition_17 Φ → ℕ) → NumberFieldFinrankCondition_17 Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : NumberFieldFinrankCondition_17 Φ, cardFlag Φ I
  have hCardIdentity_4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : NumberFieldFinrankCondition_17 Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (NumberFieldFinrankCondition_17 Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let cardCarrier_3 : (NumberFieldFinrankCondition_17 Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (grImpl I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let padicAlgCl_3 : (NumberFieldFinrankCondition_17 Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have hFieldEqPow : ∀ (a : ℕ) (p : NumberFieldFinrankCondition_17 Φ → ℕ), ∑ I, p I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (sumBound_71 (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hMulEqBy_51 : ∀ p : NumberFieldFinrankCondition_17 Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |cardCarrier_3 p| ≤ L.U * L.J := by
    intro p hp
    have hT0Impl : 0 ≤ ∑ I, (p I : ℝ) * (grImpl I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have coefficientNormInProof : ∑ I, (p I : ℝ) * (grImpl I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (grImpl I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have hT2Impl : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right hMulEqBy_78 (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) hJ0Impl
    push_cast at hnum
    have hDa := abs_le.1 hD
    have hupImpl : cardCarrier_3 p ≤ L.U * L.J / 4 := by simp only [cardCarrier_3]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ cardCarrier_3 p := by simp only [cardCarrier_3]; nlinarith
    have := abs_le.2 ⟨hlo, hupImpl⟩
    linarith
  have hAddLeFoldl : ∀ (a : ℕ) (p : NumberFieldFinrankCondition_17 Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.ParWidthFactorialBoundTestData zzImpl (fun β : {β // a ≤ rk β} => ord p β.1) (cardCarrier_3 p) (padicAlgCl_3 p) := by
    intro a p hle hp
    refine ⟨by omega, hbig, ?_, ?_, hMulEqBy_51 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := hFieldEqPow a p hp
      omega
    · have : padicAlgCl_3 p ≤ c + 7 * S₀ := by simp only [padicAlgCl_3]; omega
      omega
  have honeImpl : varLocalHeight (1 : A.idealMvPowerSeries) ≤ L.J := by
    have h : varLocalHeight (1 : 𝓞 A.F) = 0 := by
      unfold modularFormCard.varLocalHeight
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact hJ0Impl
  have hstepImpl : ∀ (a : ℕ) (I : NumberFieldFinrankCondition_17 Φ) (p : NumberFieldFinrankCondition_17 Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.CosSinDistCondition zzImpl (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (cardCarrier_3 p) (padicAlgCl_3 p) →
      L.CosSinDistCondition zzImpl (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (cardCarrier_3 (Function.update p I (p I - 1))) (padicAlgCl_3 (Function.update p I (p I - 1))) := by
    intro a I p hIntegrableGt hI0 hlowImpl hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have hHahnSeriesIdentity : (L.U : ℝ) ^ 15 * L.x ≤ grImpl I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have hOneIdentity_12 : grImpl I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have dirInProof_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (grImpl I.1.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzImpl l)) ∧
          ∀ β : {β // a ≤ rk β}, natDegreeIdentity (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.idealMvPowerSeries) * 1 else 0 := by
      intro N hN
      obtain ⟨comapIffValuation, -, hBoundedDegreeIdentity_16, hAddBound_17, hcvImpl⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * comapIffValuation J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * comapIffValuation J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (grImpl J)
          have hInvInProof := hcvImpl J
          push_cast
          rw [abs_mul]
          by_cases hJImpl : J.card = I.1.1.card
          · rw [if_pos hJImpl] at hInvInProof
            have h1 : |(comapIffValuation J : ℝ)| ≤ 1 := by exact_mod_cast hInvInProof
            have hSubmoduleIdentityIdentity : grImpl J = grImpl I.1.1 := by simp only [submoduleIdentity_276, submoduleIdentity, hJImpl]
            calc |(N : ℝ)| * |(comapIffValuation J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (grImpl I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (grImpl J) := by
                rw [hSubmoduleIdentityIdentity, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg hJImpl] at hInvInProof
            have h0 : comapIffValuation J = 0 := abs_nonpos_iff.1 hInvInProof
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have mulLeAdd : ∀ I' : NumberFieldFinrankCondition_17 Φ, natDegreeIdentity W (Sum.inl I') (Sum.elim (fun J => N * comapIffValuation J) fun _ => 0) =
            N * phaseInProof_6 G.s Φ.g I'.1 comapIffValuation := by
          intro I'
          simp only [natDegreeIdentity, Fintype.sum_sum_type, hW, inlInrIdentity_9, inlInrEqZero_2,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact matrixEqPhase_2 Φ I' N comapIffValuation
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change natDegreeIdentity W (Sum.inl I') _ = _
          rw [mulLeAdd]
          by_cases hIooIdentity : I' = I
          · subst hIooIdentity
            rw [if_pos rfl, hBoundedDegreeIdentity_16]
          · have hNeInProof : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact hIooIdentity this.symm
            rw [if_neg hNeInProof]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                hIooIdentity (Subtype.ext (Φ.rank_inj h))
              omega
            rw [hAddBound_17 I'.1 hlt, mul_zero]
        · have hNeInProof : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg hNeInProof]
          change natDegreeIdentity W (Sum.inr ()) _ = 0
          simp only [natDegreeIdentity, Fintype.sum_sum_type, hW, inlInrEqZero, inlInrIdentity_10,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    have hBaseIdentity_5 := cardFinset_2 L hL hF.base.1 zzImpl (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (grImpl I.1.1 - 5 * L.x) (cardCarrier_3 p) (padicAlgCl_3 p)
      (hAddLeFoldl a p hle hsum) hCardEqBy_93 (by have := hFieldEqPow a p hsum; omega) hI0 one_ne_zero honeImpl hHahnSeriesIdentity hOneIdentity_12
      dirInProof_11 hSp
    have hordImpl : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) =
        fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases hIooIdentity : I' = I
        · subst hIooIdentity
          simp [α, ord]
        · have hNeInProof : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact hIooIdentity this
          rw [Function.update_of_ne hNeInProof]
          simp [ord, Function.update_of_ne hIooIdentity]
      · have hNeInProof : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNeInProof]
        rfl
    rw [hordImpl] at hBaseIdentity_5
    have hs1 := updateEqSum_2 p I (p I - 1) (fun k _ => k)
    have hs2Impl := updateEqSum_2 p I (p I - 1) (fun k I' => (k : ℝ) * (grImpl I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Impl
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hBaseIdentity_5).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (NumberFieldFinrankCondition_17 Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.CosSinDistCondition zzImpl (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (cardCarrier_3 p) (padicAlgCl_3 p)
  have hCutRank : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p →
      Inv a (Function.update p I (p I - 1)) := by
    rintro a I p hIntegrableGt hI0 ⟨hlowImpl, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepImpl a I p hIntegrableGt hI0 hlowImpl hle hsum hSp⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hlowImpl I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := updateEqSum_2 p I (p I - 1) (fun k _ => k)
      omega
  have hiterImpl : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p →
      Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p hIntegrableGt hk h
      have h1 := hCutRank a I p hIntegrableGt (by omega) h
      have h2 := ih _ hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (cardFlag Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + cardFlagFlag Φ grImpl ≤ cardCarrier_3 (cardFlag Φ) := by
      have h1 : ∑ I : NumberFieldFinrankCondition_17 Φ, (cardFlag Φ I : ℝ) * grImpl I.1.1 =
          ∑ I : NumberFieldFinrankCondition_17 Φ, (cardFlag Φ I : ℝ) * (grImpl I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [cardCarrier_3, cardFlagFlag]
      linarith
    exact ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardFlag Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : NumberFieldFinrankCondition_17 Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterImpl a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hlowImpl, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowImpl I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, hlowImpl, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => hlowImpl I (hM I)
  let submoduleZMod : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hSp).2.2.2.1 submoduleZMod (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have hSphereMembership := ((cardFinset_3 L hL _ _ _ _ _).2 hfin).2.1
  have hSubringIdentityEqLeMaxOfLeRight : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 hSphereMembership).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, submoduleZMod, natDegreeIdentity, Fintype.sum_sum_type, hW, inlInrEqZero,
        inlInrIdentity_10, zero_mul, Finset.sum_const_zero, zero_add])
    hbig (by omega) (fun _ => ho) hSubringIdentityEqLeMaxOfLeRight
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hvar).1 _ _ ?_ ?_
  · have frameInProof_12 : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at frameInProof_12
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [cardCarrier_3, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : padicAlgCl_3 p ≤ c + 7 * S₀ := by simp only [padicAlgCl_3]; omega
    omega

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
