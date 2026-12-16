module
public import P.EffectiveVojtaInequality.HeightBounds.HzeroSingle
public import P.EffectiveVojtaInequality.HeightBounds.IntersectionComponents
public import P.EffectiveVojtaInequality.HeightBounds.ComponentsExit
public import P.EffectiveVojtaInequality.HeightBounds.ExistsMulMemOfAlgebraMapMemMap
public import P.EffectiveVojtaInequality.HeightBounds.ArithmeticValuation
public import P.EffectiveVojtaInequality.HeightBounds.Aeval
public import P.EffectiveVojtaInequality.HeightBounds.FramesRoot
public import P.EffectiveVojtaInequality.HeightBounds.RhsLead
public import P.EffectiveVojtaInequality.HeightBounds.LeadCard

@[expose] public section

noncomputable section
namespace Arithmetic.V.PderivCondition
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, logHeightInProof S.β x (S.β (.inl s)) + ε * ∑ b, logHeightInProof S.β x b + (Real.log |(discr F : ℝ)| + C)

def NumberFieldFinrankCondition_5 (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.OrderReductionHypotheses x v → S.ExceptionalImpl e x ∨ logHeight (S.inlInProof_3 v) ≤ rhs S ε C x

variable {d : ℕ} (hFV : PairNumberFieldCondition_2 {d} fun C L => L + C)
include hFV

open FramesImpl in
theorem frameBound_2 (S : System) (lead : S.B → S.σ) (M : S.ModelInProof lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : PointImpl M.P.K F), S.OrderReductionHypotheses x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.matrixLead lead x v (a w) ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x (a w) t ≠ 0) →
          (∀ w, S.matrixLead lead x v (b w) ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x (b w) t ≠ 0) →
          infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := hFV M.P
    {k : S.Frame // (∀ i, imLmEqReLm M k i ≠ 0) ∧ M.P.matrixDet (imLmEqReLm M k) ≠ 0} (fun k => imLmEqReLm M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aevalEqPolynomial p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (imLmEqReLm M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have hXv : ∀ l, FramesCondition z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have hValuationIff_2 : ∀ j l, M.P.aevalEqPolynomial j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aevalEqPolynomial p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (imLmEqReLm M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (imLmEqReLm M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have hderImpl : ∀ j l, FramesCondition z (M.P.aevalEqPolynomial j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, hValuationIff_2 j l⟩) = v (M.free j).1 := by
      refine inlIdentity_27 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, hValuationIff_2 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, hValuationIff_2 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have hvImpl := FramesCondition.mprInProof Finset.univ fun l =>
          (FramesCondition.aeval hXv (pderiv l (S.ρ i))).mul (FramesCondition.totalDegreeEqC (z := z) ⟨_, hValuationIff_2 j l⟩)
        rw [← mvPolynomialIdentity_9, M.zero i, map_zero] at hvImpl
        rw [← hvImpl.aEqZero]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨hValuationIff_2 j l, congrFun hw l⟩
  have hU : ∀ k i, FramesCondition z (imLmEqReLm M k i) (S.inlInProof_8 lead x k (M.free i)) := by
    intro k i
    simp only [imLmEqReLm, System.inlInProof_8, div_eq_mul_inv]
    exact ((hXv _).mul ((hXv _).fderivIdentity (hinv _))).add (FramesCondition.natCast _)
  have hJImpl : ∀ k, FramesCondition z (M.P.matrixDet (imLmEqReLm M k)) (S.matrixLead lead x v k) := by
    intro k
    have h := FramesCondition.det (z := z) (M := Matrix.of fun i j => M.P.aevalEqPolynomial j (imLmEqReLm M k i) / imLmEqReLm M k i)
      fun i j => huDivEqMulInv (M.P.aevalEqPolynomial j) (k.2.2 (M.free i) : ℕ) (hXv _) (hXv _) (hinv _) (hderImpl j _)
        (hderImpl j _) (hUinv k i)
    refine h.yInProof ?_
    rw [System.matrixLead, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have hLeadDistinct : ∀ k, (S.matrixLead lead x v k ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x k t ≠ 0) →
      (∀ i, imLmEqReLm M k i ≠ 0) ∧ M.P.matrixDet (imLmEqReLm M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.aEqZero
    · have h := hJImpl k
      rw [h0] at h
      exact h.aEqZero
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, hLeadDistinct _ (ha w)⟩) (fun w => ⟨b w, hLeadDistinct _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold infinitePlaceMult
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(hJImpl (a w)).aevalEqC]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (imLmEqReLm M (b w) i)) ≠ 1 := by
      have hvImpl : ∀ i, z.val (imLmEqReLm M (b w) i) = S.inlInProof_8 lead x (b w) (M.free i) := fun i => (hU (b w) i).aevalEqC
      simp only [hvImpl]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(hJImpl (b w)).aevalEqC]
    by_cases h : ∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem leadLeRhs (S : System) (lead : S.B → S.σ) (hl : S.InlLeadCondition_2 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v → S.InlLeadCondition lead x →
        S.ExceptionalImpl e x ∨ logHeight (S.inlInProof_3 v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := componentsExit intersectionComponents exit S lead hl
  choose G subringMvPolynomial_2 hCf using fun j => frameBound_2 hFV S lead (M j) hε
  obtain ⟨e, H, hH, finsuppSingle_53, hptImpl⟩ := hcov G
  obtain ⟨c, hc⟩ := leadCard S lead hl
  refine ⟨e, ∑ j, |subringMvPolynomial_2 j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, finsuppSingle_53, hx⟩
  right
  obtain ⟨j, z, hzG, hzQ, hzx⟩ := hptImpl F x v hyp hn hx
  obtain ⟨a, b, ha, hb, hplImpl⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp hzG hzQ hzx a b ha hb
  have hvalImpl : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have honeImpl : z.val 1 = 1 := by
    rw [hvalImpl 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, logHeightInProof S.β x b := by
    refine arithmeticValuation (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, honeImpl]
    · intro i
      rcases (M j).inlEqValueNonpos_2 i with h | ⟨l, h⟩
      · left
        simp only [h, honeImpl]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, hvalImpl _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (hzeroSingle S F x v hyp l hs) hxl
  have h1 : subringMvPolynomial_2 j ≤ ∑ i, |subringMvPolynomial_2 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (subringMvPolynomial_2 i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at hplImpl
  simp only [rhs]
  linarith

open LogHeightEqZeroOfSubsingletonNotIsTheory in
theorem ptsLeEval (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), NumberFieldFinrankCondition_5 S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (logNonneg F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.InlLeadCondition_2 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := leadLeRhs hFV S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, mvPolynomialInProof_78 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with submoduleInProof_696
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have hderImpl : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (rhsInProof c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aevalIdentity_80 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hHyp : S.OrderReductionHypotheses (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aevalIdentity_63 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => rhsInProof c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hderImpl]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => valueNeZero_66 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have htermImpl : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * rhsInProof c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [hderImpl]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => htermImpl l, ← Finset.mul_sum, h4, mul_zero]
  have valuationCondition_92 : S.InlLeadCondition lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, submoduleInProof_696]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ hHyp valuationCondition_92 with hE | hle
  ·
    obtain ⟨H, hH0, hHs, cardFinset⟩ := hE
    refine Or.inl ⟨H, hH0, aLePow_2 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨traceEqMul, hkH⟩ := hHs.1
    have hs := aevalIdentity_63 (β := S.β ∘ Sum.inl) hkH c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = rhsInProof c traceEqMul * aeval (x ∘ Sum.inl) H := hs
    rw [cardFinset] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (valueNeZero_66 hc _)
  · right
    have hP : S.inlInProof_3 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.inlInProof_3 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.inlInProof_3]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, logHeightInProof S.β (fun l => c (S.β l) * x l) b = logHeightInProof S.β x b := fun b => by
      simp only [logHeightInProof]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end Arithmetic.V.PderivCondition
