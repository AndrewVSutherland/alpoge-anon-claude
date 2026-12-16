module

public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection
public import P.LogMeasureWeights.ConePointApproximation.MeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.InductionOnMinRevLtRevTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n r : ℕ}

theorem artinLSeriesFrames {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) : OrthonormalCondition w :=
  ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector hw

def SubMembershipCondition_5 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    ArithmeticProofFramework.Ultralimits.subMembership (fun j => a (α, j)) k ≤ ArithmeticProofFramework.Ultralimits.subMembership (fun j => a (γ, j)) k

variable {ζ : ArithmeticProofFramework.Ultralimits.BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ n)}

theorem updateRowEqDet_4 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : SubMembershipCondition_5 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → WittVectorSubfieldCarrier p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hMemInsertSelfIdentity : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have hNeInProof : α ≠ γ := ne_of_gt hMemInsertSelfIdentity
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne hNeInProof.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ hNeInProof, hd]
    · have h := hξ.mvPolynomialDvdAeval Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) hNeInProof hZImpl (artinLSeriesFrames hw')
        (fun k => ha α γ hMemInsertSelfIdentity.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem mulIdentity_1153 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : SubMembershipCondition_5 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hT : ∀ i j, i < j → T i j = 0)
    (hTuImpl : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → WittVectorSubfieldCarrier p := fun i j => ↑(hTuImpl i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have hUnivIdentity_27 : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have hVleftEqRange : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [hVleftEqRange ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hminImpl ih
      have hα : α ∉ s := fun h => lt_irrefl α (hminImpl α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, hUnivIdentity_27 _ i (Finset.mem_insert_self i s), hVleftEqRange s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [hVleftEqRange s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (hminImpl γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [hUnivIdentity_27 _ i (Finset.mem_insert_of_mem hs), hUnivIdentity_27 s i hs]
          · rw [hVleftEqRange _ i (by simp [hi, hs]), hVleftEqRange s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := updateRowEqDet_4 hξ hZImpl ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have hTsubC : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, hUnivIdentity_27 _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [hTsubC]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) hZImpl (artinLSeriesFrames (by rw [hfd]; exact hC)) hTuImpl
    _ = ξ Z C a := hfin

theorem rangeEqMax_7 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, rangeEqMax_7 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem subMembershipIdentity_12 {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    ArithmeticProofFramework.Ultralimits.subMembership (fun j : Fin (m + 1) => evalEqZero_2 (m + 1) c (i, j)) l = c i l := by
  have h := rangeEqMax_7 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem gamPos {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) :
    ∃ μ ∈ windowRange p, 0 < gam U μ := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have h0 : gam U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (hNeInProof μ (hUI hμ)) (by positivity)
    · simp [gam, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [weightInner] at h

theorem gamPosGam {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) (hfc : UnivFilterCondition_2 p (gam_2 c U)) :
    SubMembershipCondition_5 (evalEqZero_2 (m + 1) c) := by
  intro α γ hMemInsertSelfIdentity k
  rw [subMembershipIdentity_12 hc, subMembershipIdentity_12 hc]
  obtain ⟨μ, hμ, hpos⟩ := gamPos hUI ok
  have h := leDefLeRflMem hfc hMemInsertSelfIdentity k μ hμ
  simp only [gam_2, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

theorem rangeEqSub (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, rangeEqSub f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem logLeFinrank {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (hfnImpl : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [logLeFinrank (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [rangeEqSub f i n hi', rangeEqSub g i n hi', hfnImpl, hgn, sub_zero, sub_zero]

theorem minEqRange (n : ℕ) (f g : ℕ → ℝ) (hfnImpl : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g hfnImpl hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ArtinLSeries.ProjectiveLineCones.InductionOnMinRevLtRevTheory_2

namespace ArtinLSeries.ProjectiveLineCones.InductionOnMinRevLtRevTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5 ArtinLSeries.ProjectiveLineCones.InductionOnMinRevLtRevTheory_2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem matrixEqCone_13 (hUI : U ⊆ windowRange p) (hξ : LamGamCondition S U lam m ξ) (hc : AntitoneCondition (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : AntitoneCondition (m + 1) c') (hZImpl : IsUniformLocal fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) :
    conePairing (ξ Z w (evalEqZero_2 (m + 1) c)) (ξ Z w (evalEqZero_2 (m + 1) c')) = coneInProof_3 p (m + 1) (gam_2 c U) (gam_2 c' U) := by
  rw [hξ.2.gram Z w _ _ hZImpl hw, Fintype.sum_prod_type]
  unfold coneInProof_3
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (evalEqZero_2 (m + 1) c (α, j) : ℝ) *
      Ultralimits.cardEqT (Fin (r + 1)) (m + 1) (weightInner p (gam U) (gam U)) (α, j) (β, k) * (evalEqZero_2 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (evalEqZero_2 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * weightInner p (gam U) (gam U)) * (evalEqZero_2 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Ultralimits.cardEqT, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Ultralimits.cardEqT, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), AntitoneCondition (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (evalEqZero_2 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * weightInner p (gam U) (gam U)) * (evalEqZero_2 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        weightInner p (gam U) (gam U) := by
    intro j k
    simp only [evalEqZero_2]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [minEqRange (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [ZeroFreeHalfPlane.Cone.cardEqT, gam_2, ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory.foldrEq, ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity hUI,
    ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory.measurePrimeIdentity_16]
  rw [Finset.sum_mul]

theorem matrixEqConeRev (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hfc : UnivFilterCondition_2 p (gam_2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y) (hfy : UnivFilterCondition_2 p (gam_2 y U))
    (hZImpl : IsUniformLocal fun ω α => Z α ω) {x : WittVectorSubfieldCarrier p} {v : ℤ} (hxv : IsUnit (x - (v : WittVectorSubfieldCarrier p))) :
    conePairing (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) =
      coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, coefficientNormInProof, hCoefficientNorm, hT2Impl, hMulEqBy_14⟩ := isUnitEqMatrix r x (v : WittVectorSubfieldCarrier p) hxv
  have hE : IsUniformLocal fun ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := aevalIdentityGt hZImpl _
  have hptImpl : ∀ α ω, aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]
    push_cast
    rfl
  have hL : (fun α ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact hptImpl α ω
  have hValueNonneg_33 : IsUniformLocal fun ω α => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (hptImpl α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) *
      (matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_53 r (v : WittVectorSubfieldCarrier p) := by
    rw [Matrix.one_mul]
    ext i l
    simp only [Matrix.map_apply, matrixInProof_53]
    push_cast
    rfl
  have finiteIndexInProof_17 : coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v = ξ Z (matrixInProof_53 r (v : WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) y) :=
    calc coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v
        = S.gramEqDet (gam U) (m + 1) (fun α ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (evalEqZero_2 (m + 1) y) := coneEqGam S hy hU hUI hE
      _ = ξ (fun α ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (evalEqZero_2 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (evalEqZero_2 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
            (evalEqZero_2 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ hZImpl hValueNonneg_33 (artinLSeriesFrames (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (matrixInProof_53 r (v : WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) y) := by rw [hM]
  have e2 : matrixInProof_53 r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [matrixEqOne_9, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have hAntitoneConditionIdentity_2 : AntitoneCondition (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have hrule : ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) = ξ Z C (evalEqZero_2 (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, mulIdentity_1153 (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 hZImpl (gamPosGam hUI ok hc hfc) (fun i j hij => hT2Impl (Fin.rev_lt_rev.mpr hij))
      (fun i => hMulEqBy_14 _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (evalEqZero_2 (m + 1) fun i => c (Fin.rev i)) hZImpl (artinLSeriesFrames hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        evalEqZero_2 (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = evalEqZero_2 (m + 1) c := by
      funext q
      simp [evalEqZero_2]
    rw [hw] at hs
    exact hs.symm
  rw [finiteIndexInProof_17, h1, mulIdentity_1153 (T := T₁) (C := C) hξ.2 hZImpl (gamPosGam hUI ok hy hfy)
    (fun i j hij => coefficientNormInProof (OrderDual.toDual_lt_toDual.mpr hij)) hCoefficientNorm hC, hrule,
    matrixEqCone_13 S hUI hξ hy hAntitoneConditionIdentity_2 hZImpl (artinLSeriesFrames hC)]
  rfl

end ArtinLSeries.ProjectiveLineCones.InductionOnMinRevLtRevTheory
