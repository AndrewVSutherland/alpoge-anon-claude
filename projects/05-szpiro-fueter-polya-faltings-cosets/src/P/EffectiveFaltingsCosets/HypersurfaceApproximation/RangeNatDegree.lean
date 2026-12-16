module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.NatDegreeMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Finset MvPolynomial Arithmetic.V.EffectiveForm

namespace ValuationConditionGCondition_2

section Bounds
variable {G G' : ℕ → ℕ}

theorem bStrictBound (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem powBoundInProof_6 (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (bStrictBound hG _).le

theorem addLeMax (hG : ValuationCondition G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := bStrictBound hG (G^[n] b)
    omega

theorem powBoundInProof_38 (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    powBoundInProof_6 hJImpl.1 g (by have := addLeMax hJImpl.1 g 99; omega)
  have h3 : jump G g ≤ G' g := by simpa using hJImpl.2 g
  exact h2.trans h3

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩ := h
  exact ⟨H, hH, ⟨hdegImpl.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, logHeightLeFinrank⟩

theorem quotOfSize {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, h0, he⟩

theorem natAbsLePow_4 (hG : ValuationCondition G) {g n D m : ℕ} (hn : n ≤ G g) (hD : D ≤ G g) (hm : m ≤ g) :
    n * (D + 1) ^ m + 1 ≤ G (G g) := by
  have hg : g ≤ G g := (bStrictBound hG g).le
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.2 _

end Bounds

theorem supportLeCard_2 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ hdd => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun hdd)
    _ = (D + 1) ^ Fintype.card ι := by simp

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
def rangeNatDegree_15 (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

theorem coeffMembership_12 {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ rangeNatDegree_15 W := by
  classical
  unfold rangeNatDegree_15
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

theorem coeffEqA {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ rangeNatDegree_15 W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold rangeNatDegree_15 at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

theorem powBoundInProof_886 {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : Arithmetic.V.PointImpl K F)
    (hSA : ∀ a ∈ rangeNatDegree_15 W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (hMem_27 : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ ν : ℝ} {D : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hD : ∀ k, (W.coeff k).totalDegree ≤ D)
    (hwS : ∀ a ∈ rangeNatDegree_15 W, w (z.val a) ≤ ν) (hwy : ∀ i, w (z.val (y i)) ≤ μ) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * (ν * μ ^ D) ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ ν * μ ^ D) := by
  classical
  set n := W.natDegree
  have hvalImpl : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [Arithmetic.V.PointImpl.val, hx]
  have hCNotMemAdjoin : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (coeffMembership_12 hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have hB : 1 ≤ ν * μ ^ D := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hμ)
  have hprodImpl : ∀ k, ∀ d ∈ (W.coeff k).support,
      w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ ^ D := by
    intro k d hd
    rw [map_prod w]
    calc ∏ i ∈ d.support, w (z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ∏ i ∈ d.support, μ ^ d i := by
          refine Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => ?_
          rw [map_pow, w.map_pow, ← hvalImpl]
          exact pow_le_pow_left₀ (w.nonneg _) (hwy i) _
      _ = μ ^ (∑ i ∈ d.support, d i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ D := pow_le_pow_right₀ hμ ((le_totalDegree hd).trans (hD k))
  have htermImpl : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, hCNotMemAdjoin k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ν * μ ^ D := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← hvalImpl]
    exact mul_le_mul (hwS _ (coeffMembership_12 hk hd)) (hprodImpl k d hd) (w.nonneg _) (by linarith)
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, hCNotMemAdjoin k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * (ν * μ ^ D) := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => htermImpl k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have hRangeIdentity_7 : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have hAevalIdentity_57 : (⟨ρ, hMem_27⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, hMem_27⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← hRangeIdentity_7]
    simp only [hb]
  have hAevalIdentity_32 : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [hvalImpl ρ hMem_27]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ hAevalIdentity_57
  have hs : (0 : ℝ) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(Arithmetic.V.DerivationCharZeroTheory.maxBound_25 w n _ _ hAevalIdentity_32).trans (max_le ?_ ?_), fun hw =>
    Arithmetic.V.DerivationCharZeroTheory.maxLeRange_5 w hw n _ _ hB (fun k hk => ?_) hAevalIdentity_32⟩
  · push_cast
    nlinarith
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    have := sum_le_sum fun k hk => hbw k (mem_range.mp hk)
    linarith
  · rw [map_sum]
    exact Arithmetic.V.DerivationCharZeroTheory.abvLeM hw _ _ (by linarith)
      (htermImpl k (mem_range.mp hk))

end Relation

end ValuationConditionGCondition_2

open ValuationConditionGCondition_2 in
theorem modelConditionPowBound : ValuationConditionGCondition_2 := by
  classical
  intro G G' hJImpl hT E g γ ι _ _ c y f hc hy hf hO F _ z hz w μ ν hμ hν hwy hwc
  have hG := hJImpl.1
  have hframesInProof : SizeCalculus.ModelCondition G := hT.1
  have hg1 : G g ≤ G' g := by simpa using powBoundInProof_38 hJImpl g (n := 1) (by norm_num)
  have hg0 : g ≤ G' g := (bStrictBound hG g).le.trans hg1
  have hg2 : G (G g) ≤ G' g := by simpa using powBoundInProof_38 hJImpl g (n := 2) (by norm_num)
  set A := Algebra.adjoin (gen c) (Set.range y) with hA
  have hmem : f ∈ (⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    refine hO V.1 (fun a ha => V.2 ?_) fun i => V.2 (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact A.algebraMap_mem (⟨a, ha⟩ : gen c)
  rw [iInf_valuationSubring_superset] at hmem
  have hclImpl : IsIntegral (Subring.closure (A : Set E.K)) f := (mem_integralClosure_iff _ _).1 hmem
  have hint : IsIntegral A f := by
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    exact IsIntegral.map_of_comp_eq (Subring.inclusion hle) (RingHom.id E.K) (by ext; rfl) hclImpl
  obtain ⟨W, hW, hdegImpl, hcoeff, hWfImpl⟩ := hframesInProof.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y f hc hy hf hint
  have hDerivativeIdentity_2 : g ≤ G g := (bStrictBound hG g).le
  have rangeConst : E.FamImpl (G g) c := ⟨hc.1.trans hDerivativeIdentity_2, hc.2.1.trans hDerivativeIdentity_2, fun l => algOfSize (hc.2.2 l) hDerivativeIdentity_2⟩
  have hAlgOfSize_7 : ∀ x, AlgOfSize (G' g) E.y x → x ∈ z.A := fun x hx => (hz x hx).1
  have hSA : ∀ a ∈ rangeNatDegree_15 W, a ∈ z.A := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := coeffEqA ha
    exact hAlgOfSize_7 _ (algOfSize ((hcoeff k).2 d) hg1)
  have hwS : ∀ a ∈ rangeNatDegree_15 W, w (z.val a) ≤ ν := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := coeffEqA ha
    exact hwc _ (quotOfSize (hframesInProof.2.2.2.2.1 E (G g) γ c _ rangeConst ((hcoeff k).2 d) ((W.coeff k).coeff d).2) hg2)
      (hAlgOfSize_7 _ (algOfSize ((hcoeff k).2 d) hg1))
  have hyA : ∀ i, y i ∈ z.A := fun i => hAlgOfSize_7 _ (algOfSize (hy.2.2 i) hg0)
  have hfA : f ∈ z.A := hAlgOfSize_7 _ (algOfSize hf hg0)
  obtain ⟨h1, h2⟩ := powBoundInProof_886 hW hWfImpl z hSA hyA hfA w hμ hν (fun k => (hcoeff k).1) hwS hwy
  have hRangeEqBy_2 : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ ((natAbsLePow_4 hG hdegImpl le_rfl hy.2.1).trans hg2)
    gcongr
    refine (sum_le_sum fun k _ => supportLeCard_2 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have hpowImpl : μ ^ G g ≤ μ ^ G' g := pow_le_pow_right₀ hμ hg1
  have realInProof_32 : 0 ≤ ν := by linarith
  have hB : 0 ≤ ν * μ ^ G g := mul_nonneg realInProof_32 (pow_nonneg (by linarith) _)
  refine ⟨h1.trans (le_trans (mul_le_mul (Nat.cast_le.2 hRangeEqBy_2) (mul_le_mul_of_nonneg_left hpowImpl realInProof_32) hB
    (Nat.cast_nonneg _)) (le_of_eq (by ring))), fun hw => (h2 hw).trans (mul_le_mul_of_nonneg_left hpowImpl realInProof_32)⟩

end Corollaries.LogCotangent
