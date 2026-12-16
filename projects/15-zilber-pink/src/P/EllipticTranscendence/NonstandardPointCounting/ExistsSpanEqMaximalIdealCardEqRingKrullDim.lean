import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.TrichotomousSndSumFinsuppEquivProdTheory

open scoped NNReal ENNReal

noncomputable section

def asIdealEqP {ArithmeticSubmoduleMatrixCarrier : Type} [Fintype ArithmeticSubmoduleMatrixCarrier] (f : ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : ℕ := ∑ j, f j

theorem mLeAdd {ArithmeticSubmoduleMatrixCarrier : Type} [Fintype ArithmeticSubmoduleMatrixCarrier] (f g : ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : asIdealEqP (f + g) = asIdealEqP f + asIdealEqP g := by
  simp [asIdealEqP, Finset.sum_add_distrib]

def rangeIdentity_73 {ArithmeticSubmoduleMatrixCarrier : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : ArithmeticSubmoduleMatrixCarrier →₀ ℕ := ∑ i, χ i • b i

theorem rangeIdentityEqZero {ArithmeticSubmoduleMatrixCarrier : Type} {r : ℕ} (b : Fin r → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : rangeIdentity_73 0 b = 0 := by
  simp [rangeIdentity_73]

theorem rangeIdentityIdentity_5 {ArithmeticSubmoduleMatrixCarrier : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (i : Fin r) :
    rangeIdentity_73 (χ + Pi.single i 1) b = rangeIdentity_73 χ b + b i := by
  simp only [rangeIdentity_73, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def lamInProof_59 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem lamEqOne_3 {r : ℕ} (lam : Fin r → ℂ) : lamInProof_59 lam 0 = 1 := by
  simp [lamInProof_59]

theorem lamIdentity_103 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    lamInProof_59 lam (χ + Pi.single i 1) = lamInProof_59 lam χ * lam i := by
  simp only [lamInProof_59, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem addEqMul_24 {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    UnlikelyIntersections.B.mvPowerSeries_8 x (a + b) = UnlikelyIntersections.B.mvPowerSeries_8 x a * UnlikelyIntersections.B.mvPowerSeries_8 x b := by
  simp [UnlikelyIntersections.B.mvPowerSeries_8, pow_add, Finset.prod_mul_distrib]

theorem addIdentity_1060 {ArithmeticSubmoduleMatrixCarrier : Type} {ℓ : ℕ} (κ : ArithmeticSubmoduleMatrixCarrier → Fin ℓ → ℚ) (a b : ArithmeticSubmoduleMatrixCarrier →₀ ℕ) :
    UnlikelyIntersections.F.zilberPinkHeightsIdentity κ (a + b) = UnlikelyIntersections.F.zilberPinkHeightsIdentity κ a + UnlikelyIntersections.F.zilberPinkHeightsIdentity κ b := by
  unfold UnlikelyIntersections.F.zilberPinkHeightsIdentity
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem wellFoundedInProof {ArithmeticSubmoduleMatrixCarrier : Type} [Finite ArithmeticSubmoduleMatrixCarrier] (lt : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Prop)
    [IsStrictTotalOrder (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) lt] (haddImpl : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := ArithmeticSubmoduleMatrixCarrier →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases hd0Impl : d = 0
  · rw [hd0Impl, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := haddImpl 0 d (f m) (h0 d hd0Impl)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim {ArithmeticSubmoduleMatrixCarrier : Type} [Finite ArithmeticSubmoduleMatrixCarrier] (E : Set (ArithmeticSubmoduleMatrixCarrier →₀ ℕ)) :
    ∃ G : Finset (ArithmeticSubmoduleMatrixCarrier →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem lamIdentity_58 {ArithmeticSubmoduleMatrixCarrier : Type} [Fintype ArithmeticSubmoduleMatrixCarrier] {r : ℕ} (lt : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (haddImpl : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (ArithmeticSubmoduleMatrixCarrier →₀ ℕ)) (bs bs' : Fin r → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : ArithmeticSubmoduleMatrixCarrier →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (b0Impl : ArithmeticSubmoduleMatrixCarrier →₀ ℕ), b0Impl ∉ E ∧ b + rangeIdentity_73 χ bs' = b0Impl + rangeIdentity_73 χ bs ∧
      asIdealEqP b ≤ asIdealEqP b0Impl + (∑ i, asIdealEqP (bs i)) * ∑ i, χ i ∧
      ∀ (ν : ArithmeticSubmoduleMatrixCarrier → ℂ) (lam : Fin r → ℂ), (∀ i, UnlikelyIntersections.B.mvPowerSeries_8 ν (bs i) = lam i * UnlikelyIntersections.B.mvPowerSeries_8 ν (bs' i)) →
        UnlikelyIntersections.B.mvPowerSeries_8 ν b = lamInProof_59 lam χ * UnlikelyIntersections.B.mvPowerSeries_8 ν b0Impl := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact haddImpl _ _ δ (hlt i)
    obtain ⟨χ, b0Impl, hb0Impl, hidImpl, hdegImpl, hmonImpl⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), b0Impl, hb0Impl, ?_, ?_, ?_⟩
    · rw [rangeIdentityIdentity_5, rangeIdentityIdentity_5, hδ]
      calc bs i + δ + (rangeIdentity_73 χ bs' + bs' i) = (bs' i + δ + rangeIdentity_73 χ bs') + bs i := by abel
        _ = (b0Impl + rangeIdentity_73 χ bs) + bs i := by rw [hidImpl]
        _ = b0Impl + (rangeIdentity_73 χ bs + bs i) := by abel
    · have e1 : asIdealEqP b = asIdealEqP (bs i) + asIdealEqP δ := by rw [hδ]; exact mLeAdd _ _
      have e2 : asIdealEqP (bs' i + δ) = asIdealEqP (bs' i) + asIdealEqP δ := mLeAdd _ _
      have e3Impl : asIdealEqP (bs i) ≤ ∑ k, asIdealEqP (bs k) :=
        Finset.single_le_sum (f := fun k => asIdealEqP (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have e4 : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [e4, mul_add, mul_one]
      generalize (∑ k, asIdealEqP (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, asIdealEqP (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [lamIdentity_103, hδ, addEqMul_24, hrel i, mul_assoc, ← addEqMul_24, hmonImpl ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [rangeIdentityEqZero], by simp, fun ν lam _ => by simp [lamEqOne_3]⟩

def finsuppEquivFunOnFinite_26 {Y ArithmeticSubmoduleMatrixCarrier : Type} [Finite ArithmeticSubmoduleMatrixCarrier] (γ : Y ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : ArithmeticSubmoduleMatrixCarrier →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def finsuppEquivFunOnFinite_24 {Y ArithmeticSubmoduleMatrixCarrier : Type} [Finite Y] [Finite ArithmeticSubmoduleMatrixCarrier] {r : ℕ} (aevalIdentity_3 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Fin r → ℕ)
    (naturalInProof_90 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (γ : Y ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : Y ⊕ (Fin r ⊕ ArithmeticSubmoduleMatrixCarrier) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (aevalIdentity_3 (finsuppEquivFunOnFinite_26 γ)) (fun j => naturalInProof_90 (finsuppEquivFunOnFinite_26 γ) j)))

def mvPowerSeries_36 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem mvPowerSeriesIdentity_26 {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (mvPowerSeries_36 e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem mvPowerSeriesEqZero_5 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (mvPowerSeries_36 e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold mvPowerSeries_36
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem aevalIdentityIdentity_124 {Y ArithmeticSubmoduleMatrixCarrier : Type} [Finite Y] [Finite ArithmeticSubmoduleMatrixCarrier] {r : ℕ} (aevalIdentity_3 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Fin r → ℕ)
    (naturalInProof_90 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (γ : Y ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ) :
    UnlikelyIntersections.B.finsuppSumFinsuppEquivProdFinsupp_2 (finsuppEquivFunOnFinite_24 aevalIdentity_3 naturalInProof_90 γ) = naturalInProof_90 (finsuppEquivFunOnFinite_26 γ) := by
  ext j
  simp only [UnlikelyIntersections.B.finsuppSumFinsuppEquivProdFinsupp_2, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem injectiveInProof_179 {Y ArithmeticSubmoduleMatrixCarrier : Type} [Fintype Y] [Fintype ArithmeticSubmoduleMatrixCarrier] {r : ℕ} (aevalIdentity_3 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Fin r → ℕ)
    (naturalInProof_90 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (bs bs' : Fin r → ArithmeticSubmoduleMatrixCarrier →₀ ℕ)
    (hidImpl : ∀ b, b + rangeIdentity_73 (aevalIdentity_3 b) bs' = naturalInProof_90 b + rangeIdentity_73 (aevalIdentity_3 b) bs) :
    Function.Injective (finsuppEquivFunOnFinite_24 (Y := Y) aevalIdentity_3 naturalInProof_90) := by
  intro gcdInProof_2 gcdInProof_3 h
  have hY : ∀ y, gcdInProof_2 (Sum.inl y) = gcdInProof_3 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have hCLeHi : aevalIdentity_3 (finsuppEquivFunOnFinite_26 gcdInProof_2) = aevalIdentity_3 (finsuppEquivFunOnFinite_26 gcdInProof_3) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have hb0Impl : naturalInProof_90 (finsuppEquivFunOnFinite_26 gcdInProof_2) = naturalInProof_90 (finsuppEquivFunOnFinite_26 gcdInProof_3) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have hnuImpl : finsuppEquivFunOnFinite_26 gcdInProof_2 = finsuppEquivFunOnFinite_26 gcdInProof_3 := by
    have h1 := hidImpl (finsuppEquivFunOnFinite_26 gcdInProof_2)
    have h2 := hidImpl (finsuppEquivFunOnFinite_26 gcdInProof_3)
    rw [hCLeHi, hb0Impl, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun hnuImpl j

theorem prodIdentity_182 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    UnlikelyIntersections.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [UnlikelyIntersections.B.wt]

theorem eNNRealLeMul {Y ArithmeticSubmoduleMatrixCarrier : Type} [Fintype Y] [Fintype ArithmeticSubmoduleMatrixCarrier] {r : ℕ} (aevalIdentity_3 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Fin r → ℕ)
    (naturalInProof_90 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (C : ℕ)
    (hdegImpl : ∀ b, asIdealEqP b ≤ asIdealEqP (naturalInProof_90 b) + C * ∑ i, aevalIdentity_3 b i)
    (ackBound_4 : Y ⊕ ArithmeticSubmoduleMatrixCarrier → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ ackBound_4 k) (γ : Y ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ) :
    UnlikelyIntersections.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : ArithmeticSubmoduleMatrixCarrier => s)))
      (finsuppEquivFunOnFinite_24 aevalIdentity_3 naturalInProof_90 γ) ≤ UnlikelyIntersections.B.wt ackBound_4 γ := by
  rw [prodIdentity_182, prodIdentity_182, ENNReal.coe_le_coe]
  have hd := hdegImpl (finsuppEquivFunOnFinite_26 γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : ArithmeticSubmoduleMatrixCarrier => s)) k)
      ^ (finsuppEquivFunOnFinite_24 aevalIdentity_3 naturalInProof_90 γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, aevalIdentity_3 (finsuppEquivFunOnFinite_26 γ) i + asIdealEqP (naturalInProof_90 (finsuppEquivFunOnFinite_26 γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + asIdealEqP (finsuppEquivFunOnFinite_26 γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, aevalIdentity_3 (finsuppEquivFunOnFinite_26 γ) i + asIdealEqP (naturalInProof_90 (finsuppEquivFunOnFinite_26 γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + asIdealEqP (finsuppEquivFunOnFinite_26 γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, ackBound_4 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem elimIdentity_126 {Y ArithmeticSubmoduleMatrixCarrier : Type} [Fintype Y] [Fintype ArithmeticSubmoduleMatrixCarrier] {r : ℕ} (aevalIdentity_3 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Fin r → ℕ)
    (naturalInProof_90 : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → ArithmeticSubmoduleMatrixCarrier →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : ArithmeticSubmoduleMatrixCarrier → ℂ) (γ : Y ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ)
    (hm : UnlikelyIntersections.B.mvPowerSeries_8 ν (finsuppEquivFunOnFinite_26 γ) = lamInProof_59 lam (aevalIdentity_3 (finsuppEquivFunOnFinite_26 γ)) * UnlikelyIntersections.B.mvPowerSeries_8 ν (naturalInProof_90 (finsuppEquivFunOnFinite_26 γ))) :
    UnlikelyIntersections.B.mvPowerSeries_8 (Sum.elim y (Sum.elim lam ν)) (finsuppEquivFunOnFinite_24 aevalIdentity_3 naturalInProof_90 γ) = UnlikelyIntersections.B.mvPowerSeries_8 (Sum.elim y ν) γ := by
  have h1 : UnlikelyIntersections.B.mvPowerSeries_8 (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * UnlikelyIntersections.B.mvPowerSeries_8 ν (finsuppEquivFunOnFinite_26 γ) := by
    simp only [UnlikelyIntersections.B.mvPowerSeries_8, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : UnlikelyIntersections.B.mvPowerSeries_8 (Sum.elim y (Sum.elim lam ν)) (finsuppEquivFunOnFinite_24 aevalIdentity_3 naturalInProof_90 γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (lamInProof_59 lam (aevalIdentity_3 (finsuppEquivFunOnFinite_26 γ)) * UnlikelyIntersections.B.mvPowerSeries_8 ν (naturalInProof_90 (finsuppEquivFunOnFinite_26 γ))) := by
    simp only [UnlikelyIntersections.B.mvPowerSeries_8, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, lamInProof_59]; rfl
  rw [h1, h2, hm]

theorem minBound_7 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end UnlikelyIntersections.B.TrichotomousSndSumFinsuppEquivProdTheory

namespace UnlikelyIntersections.B

open scoped NNReal ENNReal

theorem wellFoundedExistsSpanEqMaximal : UnlikelyIntersections.B.IsStrictTotalOrderCondition := by
  intro Y ArithmeticSubmoduleMatrixCarrier _ _ ℓ lt hlt haddImpl h0 κ
  have := hlt
  classical
  have hwf := TrichotomousSndSumFinsuppEquivProdTheory.wellFoundedInProof lt haddImpl h0
  let E : Set (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) := {b | ∃ b', lt b' b ∧ UnlikelyIntersections.F.zilberPinkHeightsIdentity κ b' = UnlikelyIntersections.F.zilberPinkHeightsIdentity κ b}
  obtain ⟨G, hGE, hG⟩ := TrichotomousSndSumFinsuppEquivProdTheory.exists_span_eq_maximalIdeal_card_eq_ringKrullDim E
  let bs : Fin G.card → ArithmeticSubmoduleMatrixCarrier →₀ ℕ := fun i => (G.equivFin.symm i : ArithmeticSubmoduleMatrixCarrier →₀ ℕ)
  have hBsInProof_4 : ∀ i, ∃ b', lt b' (bs i) ∧ UnlikelyIntersections.F.zilberPinkHeightsIdentity κ b' = UnlikelyIntersections.F.zilberPinkHeightsIdentity κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' hbs' using hBsInProof_4
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ b1Impl b2Impl, b1Impl ∉ E → b2Impl ∉ E → UnlikelyIntersections.F.zilberPinkHeightsIdentity κ b1Impl = UnlikelyIntersections.F.zilberPinkHeightsIdentity κ b2Impl → b1Impl = b2Impl := by
    intro b1Impl b2Impl h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) b1Impl b2Impl ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨b1Impl, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨b2Impl, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(hbs' i).1, (hbs' i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose aevalIdentity_3 naturalInProof_90 aevalIdentity_915 hidImpl hdegImpl hmonImpl using
    TrichotomousSndSumFinsuppEquivProdTheory.lamIdentity_58 lt hwf haddImpl E bs bs' hgen (fun i => (hbs' i).1)
  have he : Function.Injective (TrichotomousSndSumFinsuppEquivProdTheory.finsuppEquivFunOnFinite_24 (Y := Y) aevalIdentity_3 naturalInProof_90) := TrichotomousSndSumFinsuppEquivProdTheory.injectiveInProof_179 aevalIdentity_3 naturalInProof_90 bs bs' hidImpl
  have hr : ∀ bsInProof_2, MvPowerSeries.coeff bsInProof_2 (TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeries_36 (TrichotomousSndSumFinsuppEquivProdTheory.finsuppEquivFunOnFinite_24 (Y := Y) aevalIdentity_3 naturalInProof_90) Φ) ≠ 0 →
      ∃ a, TrichotomousSndSumFinsuppEquivProdTheory.finsuppEquivFunOnFinite_24 (Y := Y) aevalIdentity_3 naturalInProof_90 a = bsInProof_2 := by
    intro bsInProof_2 h
    by_contra hn
    exact h (TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeriesEqZero_5 _ Φ bsInProof_2 hn)
  refine ⟨TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeries_36 (TrichotomousSndSumFinsuppEquivProdTheory.finsuppEquivFunOnFinite_24 (Y := Y) aevalIdentity_3 naturalInProof_90) Φ, ?_, ?_, ?_⟩
  · rw [UnlikelyIntersections.B.mvPowerSeries_15, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨ackBound_4, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ ackBound_4 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        TrichotomousSndSumFinsuppEquivProdTheory.minBound_7 ackBound_4⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, TrichotomousSndSumFinsuppEquivProdTheory.asIdealEqP (bs i)))
      (fun _ : ArithmeticSubmoduleMatrixCarrier => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold UnlikelyIntersections.B.mvPowerSeriesCoeff_2
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeriesIdentity_26 he]
        have hw := TrichotomousSndSumFinsuppEquivProdTheory.eNNRealLeMul aevalIdentity_3 naturalInProof_90 _ hdegImpl ackBound_4 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeriesEqZero_5 _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [TrichotomousSndSumFinsuppEquivProdTheory.aevalIdentityIdentity_124, TrichotomousSndSumFinsuppEquivProdTheory.aevalIdentityIdentity_124] at hk ⊢
    exact hdist _ _ (aevalIdentity_915 _) (aevalIdentity_915 _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold UnlikelyIntersections.B.ev UnlikelyIntersections.B.mvPowerSeriesCoeff
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeriesIdentity_26 he, TrichotomousSndSumFinsuppEquivProdTheory.elimIdentity_126 aevalIdentity_3 naturalInProof_90 y lam ν γ (hmonImpl _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [TrichotomousSndSumFinsuppEquivProdTheory.mvPowerSeriesEqZero_5 _ Φ γ' hn]

end UnlikelyIntersections.B
