module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.EncardHeightLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData
  InvFunOnEqPosOfGtTheory

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_18 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg_4 (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_18 _

end HyperbolicUniformPointsCondition

private theorem encardStrictBound_2 {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem bStrictBound_2 (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem sLePow_3 (hG : ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (bStrictBound_2 hG _).le

private theorem powBoundInProof_723 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := sLePow_3 hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem iLePow (hG : ValuationCondition G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (bStrictBound_2 hG _))

private theorem subringToVal (hG : ValuationCondition G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (powBoundInProof_723 hG hij hb)

private theorem powBoundInProof_1073 (hG : ValuationCondition G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem addLeMax_19 (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := subringToVal hG hx (le_max_left i j) le_rfl
  have hy' := subringToVal hG hy (le_max_right i j) le_rfl
  have h := powBoundInProof_1073 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem mulLeMax_3 (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := subringToVal hG hx (le_max_left i j) le_rfl
  have hy' := subringToVal hG hy (le_max_right i j) le_rfl
  have h := powBoundInProof_1073 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem powBoundInProof_1415 (hG : ValuationCondition G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem inlCondition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

private theorem sizedInProof {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : SizedImpl 𝓑 P y g H) (hg : g ≤ g') :
    SizedImpl 𝓑 P y g' H where
  aevalEqAlgebraMap := h.aevalEqAlgebraMap
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  cardBound_5 := fun l => (h.cardBound_5 l).trans hg
  basis := fun l => ⟨inlCondition (h.basis l).1 hg le_rfl, inlCondition (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem explicitInequalities_4 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, hb0Impl, he⟩

private theorem valueNonnegValue {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : pointsImpl F K}
    (hT : lamInProof 𝓑 y t₀ y₀ a H₁ O) (hFinrankIdentity : ht (valueImpl O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (hValueNonneg_94 : 0 ≤ H₁) :
    MvPolynomialLenData 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, hdetImpl, -, hmem, hy, hElim_3, hτ, -, -⟩ := hT
  refine ⟨hD, hdetImpl, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have hValueNonnegIdentity_7 := valueNonneg_18 (valueImpl O 𝓑.t)
  have hPrimrecSuccEqZero_9 := valueNonneg_18 (valueImpl O y)
  have injectiveNeSubmatrix : ht (valueImpl O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (valueImpl O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have logLeSubmodule : ht (valueImpl O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (valueImpl O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have finitePlaceLeHeight : 1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have hc2Impl : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(hElim_3 l).1]
  · nlinarith [(hElim_3 l).2]

end Arith

private theorem powBoundInProof_1348 {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ hComputableGt_3 c₆ k₂ K₂ gb diagonalInProof_6 β : ℕ}
    (hG : ValuationCondition G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * hspanFinrank b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (hAddIdentity_58 : hComputableGt_3 = 2 * a * (1 + a))
    (hValueNeZero_19 : c₆ = γ * a + hComputableGt_3 * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (hAddIdentity_14 : diagonalInProof_6 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ hComputableGt_3 * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * diagonalInProof_6 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + hComputableGt_3 * (1 + a + K₂) + hComputableGt_3 * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ hAddIdentity_58 hValueNeZero_19 hk₂ hK₂ hgb hAddIdentity_14 hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * hspanFinrank b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set hComputableGt_3 := 2 * a * (1 + a) with hAddIdentity_58
  set c₆ := γ * a + hComputableGt_3 * a with hValueNeZero_19
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set diagonalInProof_6 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with hAddIdentity_14
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have FrameCondition : b ≤ G^[1] g := le_rfl
  have hHspanFinrankEqBy_2 : hspanFinrank b ≤ G^[13] g := by
    have h2 := mulLeMax_3 hG (iLePow hG 12 g) (mulLeMax_3 hG (mulLeMax_3 hG FrameCondition FrameCondition) FrameCondition)
    calc hspanFinrank b = 12 * (b * b * b) := by simp only [hspanFinrank]; ring
      _ ≤ _ := subringToVal hG h2 (by norm_num) le_rfl
  have hPowEqBy_675 : g₂ ≤ G^[17] g := by
    have h2 := addLeMax_19 hG (addLeMax_19 hG (mulLeMax_3 hG (iLePow hG 2 g) FrameCondition)
      (mulLeMax_3 hG (iLePow hG 2 g) (mulLeMax_3 hG hHspanFinrankEqBy_2 hHspanFinrankEqBy_2))) (iLePow hG 3 g)
    calc g₂ = 2 * b + 2 * (hspanFinrank b * hspanFinrank b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := subringToVal hG h2 (by norm_num) le_rfl
  have submoduleInProof_19 : a ≤ G^[18] g := powBoundInProof_1415 hG hPowEqBy_675
  have hPowEqPowBound_36 : γ ≤ G^[18] g := subringToVal hG (powBoundInProof_1415 hG FrameCondition) (by norm_num) le_rfl
  have hPowEqBy_740 : C₂ ≤ G^[24] g := by
    have h12 := addLeMax_19 hG (iLePow hG 1 g) FrameCondition
    have hb2 := addLeMax_19 hG FrameCondition (iLePow hG 2 g)
    have h3 := addLeMax_19 hG h12 (mulLeMax_3 hG submoduleInProof_19 hb2)
    exact subringToVal hG (mulLeMax_3 hG submoduleInProof_19 (addLeMax_19 hG h3 (mulLeMax_3 hG submoduleInProof_19 h3))) (by norm_num) le_rfl
  have hPowIdentity_855 : hComputableGt_3 ≤ G^[20] g :=
    subringToVal hG (mulLeMax_3 hG (mulLeMax_3 hG (iLePow hG 2 g) submoduleInProof_19) (addLeMax_19 hG (iLePow hG 1 g) submoduleInProof_19))
      (by norm_num) le_rfl
  have hPowIdentity_946 : c₆ ≤ G^[22] g :=
    subringToVal hG (addLeMax_19 hG (mulLeMax_3 hG hPowEqPowBound_36 submoduleInProof_19) (mulLeMax_3 hG hPowIdentity_855 submoduleInProof_19)) (by norm_num) le_rfl
  have IsSymmMatrixCondition : hComputableGt_3 * (1 + a) * b ≤ G^[22] g :=
    subringToVal hG (mulLeMax_3 hG (mulLeMax_3 hG hPowIdentity_855 (addLeMax_19 hG (iLePow hG 1 g) submoduleInProof_19)) FrameCondition) (by norm_num) le_rfl
  have hk1Impl : k + 1 ≤ G^[2] (g + k) :=
    subringToVal hG (addLeMax_19 hG ((sLePow_3 hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (iLePow hG 1 (g + k))) (by norm_num) le_rfl
  have hPowEqBy_620 : k₂ ≤ G^[30] (g + k) := by
    have h := mulLeMax_3 hG (mulLeMax_3 hG (mulLeMax_3 hG (iLePow hG 2 (g + k)) hk1Impl)
      (subringToVal hG hPowIdentity_946 le_rfl (by omega))) (subringToVal hG hPowEqBy_740 le_rfl (by omega))
    exact subringToVal hG h (by norm_num) le_rfl
  have hPowIdentity_537 : K₂ ≤ G^[32] (g + k) :=
    subringToVal hG (powBoundInProof_1415 hG (addLeMax_19 hG (subringToVal hG hPowEqBy_675 le_rfl (by omega)) hPowEqBy_620)) (by norm_num) le_rfl
  have hPowEqLeRfl_15 : gb ≤ G^[33] (g + k) := subringToVal hG (addLeMax_19 hG (subringToVal hG hPowEqBy_675 le_rfl (by omega)) hPowIdentity_537)
    (by norm_num) le_rfl
  have hPowEqBy_431 : diagonalInProof_6 ≤ G^[40] (g + k) := by
    have hNegAbsLeIdentity := subringToVal hG hPowEqBy_740 le_rfl (by omega : g ≤ g + k)
    have hPeriodPairIdentity_3 := subringToVal hG hPowEqBy_675 le_rfl (by omega : g ≤ g + k)
    have h := mulLeMax_3 hG (powBoundInProof_1415 hG hPowEqLeRfl_15) (addLeMax_19 hG (addLeMax_19 hG
      (addLeMax_19 hG (iLePow hG 1 (g + k)) hPowIdentity_537)
      (mulLeMax_3 hG hPowIdentity_537 hNegAbsLeIdentity)) (mulLeMax_3 hG (mulLeMax_3 hG (iLePow hG 2 (g + k)) hPeriodPairIdentity_3) hNegAbsLeIdentity))
    exact subringToVal hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (subringToVal hG hPowIdentity_946 (by norm_num) le_rfl).trans (hL' g)
  have heightLe_2 : hComputableGt_3 * (1 + a) * b ≤ G' g := (subringToVal hG IsSymmMatrixCondition (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * diagonalInProof_6 ≤ g' := by
    have h := mulLeMax_3 hG (mulLeMax_3 hG (mulLeMax_3 hG (iLePow hG 2 (g + k)) hk1Impl)
      (subringToVal hG hPowIdentity_946 le_rfl (by omega))) hPowEqBy_431
    exact ((subringToVal hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have BallEncardCondition : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := addLeMax_19 hG (iLePow hG 1 (g + k)) (mulLeMax_3 hG (subringToVal hG hPowEqPowBound_36 le_rfl (by omega))
      (addLeMax_19 hG (iLePow hG 1 (g + k)) hPowIdentity_537))
    exact (subringToVal hG h (by norm_num) le_rfl).trans (hL' _)
  have heightLe : 1 + hComputableGt_3 * (1 + a + K₂) + hComputableGt_3 * (1 + a) * b ≤ G' (g + k) := by
    have hc := subringToVal hG hPowIdentity_855 le_rfl (by omega : g ≤ g + k)
    have ha' := subringToVal hG submoduleInProof_19 le_rfl (by omega : g ≤ g + k)
    have h := addLeMax_19 hG (addLeMax_19 hG (iLePow hG 1 (g + k)) (mulLeMax_3 hG hc
      (addLeMax_19 hG (addLeMax_19 hG (iLePow hG 1 (g + k)) ha') hPowIdentity_537))) (subringToVal hG IsSymmMatrixCondition le_rfl (by omega))
    exact (subringToVal hG h (by norm_num) le_rfl).trans (hL' _)
  have BallSigCondition : G gb ≤ g' := ((subringToVal hG (powBoundInProof_1415 hG hPowEqLeRfl_15) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have BallDifferentiableOnCondition : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have hPeriodPairIdentity_3 := subringToVal hG hPowEqBy_675 le_rfl hx
    have ha' := subringToVal hG submoduleInProof_19 le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := mulLeMax_3 hG (addLeMax_19 hG
        (mulLeMax_3 hG (iLePow hG 8 _) (mulLeMax_3 hG (mulLeMax_3 hG hPeriodPairIdentity_3 hPeriodPairIdentity_3) hPeriodPairIdentity_3))
        (iLePow hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := subringToVal hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := mulLeMax_3 hG (addLeMax_19 hG hPeriodPairIdentity_3 (iLePow hG 2 _)) (addLeMax_19 hG hPeriodPairIdentity_3 (iLePow hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := subringToVal hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := addLeMax_19 hG (addLeMax_19 hG (addLeMax_19 hG hβ' ha') (mulLeMax_3 hG (mulLeMax_3 hG (iLePow hG 2 _) hPeriodPairIdentity_3)
      (powBoundInProof_1415 hG hsq))) (powBoundInProof_1415 hG (addLeMax_19 hG (subringToVal hG hPowEqLeRfl_15 le_rfl (by omega)) hN))
    exact (subringToVal hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, heightLe_2, A2, BallEncardCondition, heightLe, BallSigCondition, BallDifferentiableOnCondition⟩

private theorem hPLeMatrix
    {a γ Gg diagonalInProof_6 c₆ hComputableGt_3 K₂ k₂ C₂ b g₂ hPInProof_19 k g' H hgt H₁ H₂ S EsImpl hPInProof_16 E hPInProof_15 hPInProof_18 hP' τ w
    tt matrixInProof_43 : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (hValueNonneg_156 : 0 ≤ hPInProof_19) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (hValueNonneg_165 : 0 ≤ hPInProof_16) (hS0 : 0 ≤ S)
    (hAddIdentity_299 : k₂ = 2 * (k + 1) * c₆ * C₂) (hAddIdentity_254 : diagonalInProof_6 = hPInProof_19 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hAddIdentity_415 : hComputableGt_3 = 2 * a * (1 + a)) (hMulBound_65 : γ * a ≤ c₆) (hMulBound_67 : hComputableGt_3 * a ≤ c₆)
    (A1 : c₆ ≤ hPInProof_15) (heightLe_2 : hComputableGt_3 * (1 + a) * b ≤ hPInProof_15) (A2 : 2 * (k + 1) * c₆ * diagonalInProof_6 ≤ g')
    (BallEncardCondition : 1 + γ * (1 + K₂) ≤ hPInProof_18) (heightLe : 1 + hComputableGt_3 * (1 + a + K₂) + hComputableGt_3 * (1 + a) * b ≤ hPInProof_18)
    (hE : H / (k + 1) + hPInProof_15 * hPInProof_16 + hPInProof_18 ≤ E) (hAddIdentity_421 : H₁ = b * (1 + hgt)) (hAddIdentity_275 : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (hAddIdentity_455 : EsImpl = hPInProof_19 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + hPInProof_16)
    (hHPLeAdd : hP' ≤ Gg * (1 + (a * (EsImpl + H₂ / (k₂ + 1)) + K₂))) (hGgBound : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + EsImpl + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (httImpl : tt ≤ a * (1 + H₁ + τ + w)) (hyyImpl : matrixInProof_43 ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + matrixInProof_43 ≤ hPInProof_15 * hgt + E := by
  have hH0 : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hValueNonneg_116 : 0 ≤ H₂ := by rw [hAddIdentity_275]; positivity
  have hValueNonneg_94 : 0 ≤ H₁ := by rw [hAddIdentity_421]; positivity
  have hMulNonnegIdentity_33 : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans hMulBound_65
  have hAddIdentity_394 : 0 < k + 1 := by linarith
  have hX : hPInProof_19 * (1 + K₂ * (1 + H₂) + S) ≤ diagonalInProof_6 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [hAddIdentity_275]; linarith
    have e3Impl : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [hAddIdentity_275] at hS; linarith
    rw [hAddIdentity_254, mul_assoc]
    exact mul_le_mul_of_nonneg_left e3Impl hValueNonneg_156
  have hAddEqBy_107 : EsImpl ≤ diagonalInProof_6 * u / (g' + 1) + hPInProof_16 := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [hAddIdentity_455]; linarith
  have hLogEqMulNonneg_8 : 0 ≤ EsImpl := by rw [hAddIdentity_455]; positivity
  have hkkImpl : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have hHeightLe_6 : 0 ≤ k₂ := by rw [hAddIdentity_299]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [hAddIdentity_275]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), hAddIdentity_299]
    linarith
  have hgg : c₆ * (diagonalInProof_6 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (diagonalInProof_6 * u / (g' + 1)) = c₆ * diagonalInProof_6 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hNIdentity_2 : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one hAddIdentity_394]; linarith
    linarith
  have hExpBound_9 : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have hPolynomialGtAlgebraMap : 0 ≤ EsImpl + H₂ / (k₂ + 1) := by
    have hHeightLe_6 : 0 ≤ k₂ := by rw [hAddIdentity_299]; positivity
    positivity
  have hAddEqBy_167 : c₆ * (EsImpl + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + hPInProof_15 * hPInProof_16 := by
    have e1 : c₆ * EsImpl ≤ c₆ * (diagonalInProof_6 * u / (g' + 1)) + c₆ * hPInProof_16 := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hAddEqBy_107 hMulNonnegIdentity_33
    have e2 : c₆ * hPInProof_16 ≤ hPInProof_15 * hPInProof_16 := mul_le_mul_of_nonneg_right A1 hValueNonneg_165
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (EsImpl + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) hPolynomialGtAlgebraMap
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (EsImpl + H₂ / (k₂ + 1)) + K₂)) :=
      hHPLeAdd.trans (mul_le_mul_of_nonneg_right hGgBound hB0)
    have e3Impl : γ * a * (EsImpl + H₂ / (k₂ + 1)) ≤ c₆ * (EsImpl + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right hMulBound_65 hPolynomialGtAlgebraMap
    have e4 : γ * (1 + (a * (EsImpl + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (EsImpl + H₂ / (k₂ + 1)) := by ring
    linarith
  · have hHeightLe_15 : 0 ≤ hComputableGt_3 := by rw [hAddIdentity_415]; positivity
    have e1 : tt + matrixInProof_43 ≤ hComputableGt_3 * (1 + H₁ + τ) := by
      have e3Impl : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have e5 : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = hComputableGt_3 * (1 + H₁ + τ) := by rw [hAddIdentity_415]; ring
      linarith
    have e4 : hComputableGt_3 * (1 + H₁ + τ) ≤ hComputableGt_3 * (1 + H₁ + (a * (1 + H₁ + EsImpl + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) hHeightLe_15
    have e6 : hComputableGt_3 * a * (EsImpl + H₂ / (k₂ + 1)) ≤ c₆ * (EsImpl + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      hMulBound_67 hPolynomialGtAlgebraMap
    have intermediateFieldIndepConditionMap : hComputableGt_3 * (1 + a) * b * hgt ≤ hPInProof_15 * hgt := mul_le_mul_of_nonneg_right heightLe_2 hp0
    have subNeZero : hComputableGt_3 * (1 + H₁ + (a * (1 + H₁ + EsImpl + H₂ / (k₂ + 1)) + K₂)) =
        hComputableGt_3 * (1 + a + K₂) + hComputableGt_3 * (1 + a) * b + hComputableGt_3 * (1 + a) * b * hgt +
          hComputableGt_3 * a * (EsImpl + H₂ / (k₂ + 1)) := by rw [hAddIdentity_421]; ring
    linarith

theorem liftCondition_147 : LiftCondition_86 := by
  intro hVMemL flatAlgebraMap hpreimageSub G G' hL hunitInProof_4 dataLam argumentInProof_19 hSV hNM N Q err distCone F K _ _ _ _ P t y g k g' H E T
    hC hgen hM hdegImpl coeffInProof_61 hTsubH hg' hQ hcard hE
  classical
  have hG : ValuationCondition G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := dataLam F K P t y g (height P) hC hM hdegImpl le_rfl
  have hP0 : 0 ≤ height P := heightNonneg_4 P
  have hH0 : 0 ≤ H := hP0.trans coeffInProof_61
  obtain ⟨-, -, hHeightLe_23, -, -⟩ := flatAlgebraMap F K 𝓑
  set b := G g with hb
  set r := b + 2 * hspanFinrank b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * hspanFinrank b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set hComputableGt_3 := 2 * a * (1 + a) with hAddIdentity_58
  set c₆ := γ * a + hComputableGt_3 * a with hValueNeZero_19
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set diagonalInProof_6 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with hAddIdentity_14
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have hGenusEqCardLe : functionFieldGenus F K ≤ b := hHeightLe_23.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (bStrictBound_2 hG g)
  have ha1Impl : 1 ≤ a := (Nat.zero_le g₂).trans_lt (bStrictBound_2 hG g₂)
  have hAddEqBy_31 : b ≤ g₂ := by omega
  obtain ⟨A1, heightLe_2, A2, BallEncardCondition, heightLe, BallSigCondition, BallDifferentiableOnCondition⟩ := powBoundInProof_1348 (N := N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ hAddIdentity_58
    hValueNeZero_19 hk₂ hK₂ hgb hAddIdentity_14 hβ
  have hS₂ : SizedImpl 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + height P)) := sizedInProof hS₁ hAddEqBy_31
  obtain ⟨notInPrime, hBad, primeFactorsInProof_6⟩ := notInPrimeBound hVMemL hunitInProof_4 hC hS₂ (inlCondition ht₀ hAddEqBy_31 le_rfl)
    (inlCondition hy₀ hAddEqBy_31 le_rfl) hM.transcendental ha1Impl
  have hNotInPrimeEqCells : notInPrime.encard ≤ ((β : ℕ) : ℕ∞) := hBad
  set H₁ : ℝ := (b : ℝ) * (1 + height P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have hValueNonneg_94 : 0 ≤ H₁ := by positivity
  have hMulEqGcongr_4 : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have hByIdentity_866 : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ ha1Impl
  have hValueNonneg_116 : 0 ≤ H₂ := by positivity
  have hGcongrIdentity : H₁ ≤ H₂ := hMulEqGcongr_4.trans (by rw [hH₂]; gcongr)
  have hAIdentity_2 : ∀ O ∈ T \ notInPrime, MvPolynomialLenData 𝓑 y₁ H₂ O := fun O hO => by
    have h := valueNonnegValue (primeFactorsInProof_6 O hO.2) (hTsubH O hO.1) (by exact_mod_cast ha1Impl) (by positivity) hH0
      hMulEqGcongr_4 hValueNonneg_94
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have hPowEqBy_435 : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [BallDifferentiableOnCondition, Nat.zero_le (G (gb + N g'))]
  have hAddEqBy_155 : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [BallDifferentiableOnCondition, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have coefficientNormInProof : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ notInPrime).encard :=
    encardStrictBound_2 hNotInPrimeEqCells hcard hPowEqBy_435
  obtain ⟨q, hLogLePow_13, hRangeBoundEqOnePoint⟩ := pointsMembership hVMemL flatAlgebraMap hunitInProof_4 hS₂ (T \ notInPrime)
    (fun O hO => (primeFactorsInProof_6 O hO.2).2.2.2.1) (fun O hO => (primeFactorsInProof_6 O hO.2).2.2.1) coefficientNormInProof
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.CardCarrier by omega)
  obtain ⟨submoduleInProof_12⟩ := hpreimageSub F K hC 𝓑.D (𝓑.CardCarrier ⊕ Option (𝓑.CardCarrier ⊕ Fin r))
  let j : 𝓑.CardCarrier ↪ Option (𝓑.CardCarrier ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.CardCarrier ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have hCardEqBy_19 : Fintype.card (Option (𝓑.CardCarrier ⊕ Fin r)) = Fintype.card 𝓑.CardCarrier + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have hCardEqBy_62 : Fintype.card (Option (𝓑.CardCarrier ⊕ Fin r)) ≤ g₂ := by
    rw [hCardEqBy_19]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, hyInProof_2, B, hnU, hΦ, h𝒰, hSc, powerSeriesCoeff_13, submoduleMatrix_218, hHeightLe_20, hB, hfin⟩ :=
    hSV F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.CardCarrier ⊕ Fin r)) submoduleInProof_12 j none a₀ a₁ hS₂ hGcongrIdentity
      (fun c => hAIdentity_2 _ (hLogLePow_13 c)) hRangeBoundEqOnePoint hCardEqBy_62 ho ha01
  have hEquivIdentity_4 : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ notInPrime).encard :=
    encardStrictBound_2 hNotInPrimeEqCells hcard hAddEqBy_155
  have hT2Impl : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ notInPrime) \ B).encard :=
    encardStrictBound_2 (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) hEquivIdentity_4 le_rfl
  have hZeroLeIdentity_7 : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (bStrictBound_2 hG _)
  have hAddEqBy_186 : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast hZeroLeIdentity_7
    nlinarith
  obtain ⟨x, z, hx, hVolumeBound, hzUImpl, finsuppSingle_53⟩ :=
    argumentInProof_19 N Q err distCone F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.CardCarrier (Option (𝓑.CardCarrier ⊕ Fin r)) (Fin n) submoduleInProof_12 q Φ 𝒰 S ((T \ notInPrime) \ B) hS₂.model 𝓑.hOneIdentity
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (hGcongrIdentity.trans hAddEqBy_186)) (fun c => (hAIdentity_2 _ (hLogLePow_13 c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => inlCondition (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, explicitInequalities_4 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) BallSigCondition hQ hT2Impl
  set hPInProof_16 := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with hValueNonneg_165
  have hLeMaxLeftIdentity_28 : 0 ≤ hPInProof_16 := le_max_left _ _
  have hSqrtEqSqrtPos_2 : 0 ≤ ∑ i, (ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (valueNonneg_18 _) (valueNonneg_18 _)
  set EsImpl : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y₁))) /
    (g' + 1) + hPInProof_16 with submoduleSpanInProof_53
  have hLogEqMulNonneg_8 : 0 ≤ EsImpl := by positivity
  obtain ⟨hMaxIdentity_10, hdetImpl, hsMem, hrestImpl⟩ := hfin x z EsImpl hLogEqMulNonneg_8
    (fun i => ⟨(hx i).1.2, hAIdentity_2 _ (hx i).1.1, (hx i).2.1⟩) hVolumeBound hzUImpl
    (finsuppSingle_53 Ξ powerSeriesCoeff_13 fun i w hw => hHeightLe_20 i w (Or.inl hw))
    (finsuppSingle_53 hyInProof_2 submoduleMatrix_218 fun i w hw => hHeightLe_20 i w (Or.inr hw))
  have hGLeM : functionFieldGenus F K + 2 * hspanFinrank (functionFieldGenus F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.CardCarrier ⊕ Fin r)) := by
    have h1 : hspanFinrank (functionFieldGenus F K) ≤ hspanFinrank b := by
      simp only [hspanFinrank]; gcongr
    have h2 : hspanFinrank (functionFieldGenus F K) ^ 2 ≤ hspanFinrank b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [hCardEqBy_19]; omega
  obtain ⟨P', t', y', discriminantInProof_6, coeffInProof_54, hHeightLe_22⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.CardCarrier ⊕ Fin r)) submoduleInProof_12 j none a₀ a₁
    x z hC hS₂.smooth ho hGLeM (fun i => hAIdentity_2 _ (hx i).1.1) hVolumeBound hdetImpl hsMem hrestImpl
  have hsx : ∑ i, (ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y₁))
        ≤ ∑ _i : Option (𝓑.CardCarrier ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := hAIdentity_2 _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.CardCarrier ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardEqBy_62) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, hMaxIdentity_16, hTrdeg⟩ := primeFactorsInProof_6 (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := hPLeMatrix (a := a) (γ := γ) (Gg := G (functionFieldGenus F K)) (diagonalInProof_6 := diagonalInProof_6) (c₆ := c₆)
    (hComputableGt_3 := hComputableGt_3)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (hPInProof_19 := G gb) (k := k) (g' := g')
    (hPInProof_15 := G' g) (hPInProof_18 := G' (g + k)) (by exact_mod_cast ha1Impl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 coeffInProof_61 hLeMaxLeftIdentity_28 hSqrtEqSqrtPos_2
    (by rw [hk₂]; push_cast; ring) (by rw [hAddIdentity_14]; push_cast; ring) (by rw [hAddIdentity_58]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show hComputableGt_3 * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast heightLe_2) (by exact_mod_cast A2) (by exact_mod_cast BallEncardCondition)
    (by exact_mod_cast heightLe) hE rfl rfl hsx rfl hHeightLe_22 (by exact_mod_cast hG.1 hGenusEqCardLe) (hMaxIdentity_10 none) hy1
    hMaxIdentity_16 hTrdeg
  exact ⟨⟨P', t', y', discriminantInProof_6, coeffInProof_54, e1⟩, x none, (hx none).1.1.1, e2⟩

end Corollaries.Curves
