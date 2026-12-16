module

public import P.Framework.GaussianModelRealization.PartitionPaths.PartitionProductsAndShiftBounds
public import P.Framework.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset BinaryIndex} {j : ℕ} {L : ℝ}

private theorem labIff_2 (Y : SamplePartition BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : UniformDyadicSample I j) :
    (g • ω).lab Y = (g • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  simp only [UniformDyadicSample.labIdentity_9, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem finrankBoundIff_6 (h : I ⊆ J) (h' : I' ⊆ J) (hJImpl : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → PartitionPath BinaryIndex} {x' : PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : UniformDyadicSample J j) :
    cMFieldProperties_7 (cMFieldProperties_5 x I E j) x' I' j q (g • a.restrict h, g' • a.restrict h') (g • b.restrict h, g' • b.restrict h') ↔
      cMFieldProperties_5 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => UniformDyadicSample.injectiveInProof_25 h h' hJImpl
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.restrict h, g' • ω.restrict h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.restrict h).lab (x i t) = (g • b.restrict h).lab (x i t) ∧
        (g' • a.restrict h').lab (x' t) = (g' • b.restrict h').lab (x' t)) ↔
      a.lab ((x i).add x' t) = b.lab ((x i).add x' t)
    rw [labIff_2, labIff_2, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      UniformDyadicSample.labIffFinrankBound h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem logBound_354 {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have hv0Impl : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos hv0Impl hm) hA).trans_le h1
  have hvImpl : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ hv0Impl]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos hv0Impl
  have l2Impl := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos hv0Impl hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos hv0Impl hm).ne' hA.ne',
    Real.log_mul hv0Impl.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem unionBound (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : CoeffCondition E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : PartitionPath BinaryIndex, LocalImpl (I ∪ I') E x →
      LocalImpl (I ∪ I') E x' → x.IsFiltrationOn I → x'.IsFiltrationOn I' →
        ioiLogUniv (x.add x') (I ∪ I') j ≤ ioiLogUniv x I j + ioiLogUniv x' I' j ∧
        ioiLogUniv x I j + ioiLogUniv x' I' j ≤ ioiLogUniv (x.add x') (I ∪ I') j + K * (derivMemW j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subringLeLogUniv I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.valueNonneg_3 (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI hIccEqHx => ?_⟩
  have hS (y) (hy : LocalImpl (I ∪ I') E y) :=
    succIdentity hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.valueNonneg_3 _).trans_lt (hs α)
  have := valueNonneg_31 j
  have haddImpl (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have hPosIdentity_7 (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (hIccEqHx.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (localInProof hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, haddImpl α]
    exact mul_le_mul_of_nonneg_left (hPosIdentity_7 α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (derivMemW j * (j + 1)) =
        derivMemW j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.rangeIdentity_28]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, haddImpl α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(hPosIdentity_7 α).2]

theorem existsMatrixDep_2 [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → PartitionPath BinaryIndex}
    {x' : PartitionPath BinaryIndex} (hx : ∀ i, LocalImpl (I ∪ I') E (x i)) (hx' : LocalImpl (I ∪ I') E x')
    (h : ∀ i, (x i).IsFiltrationOn I) (h' : x'.IsFiltrationOn I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : RealDepData ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      InlVleftCondition C.φ j L →
      |(C.matrixDep_2 (cMFieldProperties_5 (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - ioiLogUniv ((x i).add x') (I ∪ I') j) -
        C.matrixDep_2 (cMFieldProperties_5 x I E j) fun i => β i - ioiLogUniv (x i) I j + L * (submoduleRatFunc (I ∪ I') j - submoduleRatFunc I j)| ≤
      L * (2 / 2 ^ j) + K * (derivMemW j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := strictMonoEqUniv hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := unionBound hd he
  obtain ⟨c, hc⟩ := equivLtCard subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have hCardLeCardIdentity_2 := (card_le_card subset_union_right).trans hj'
  haveI := UniformDyadicSample.nonempty_of_isPushforward ((card_le_card subset_union_left).trans hj')
  haveI := UniformDyadicSample.nonempty_of_isPushforward hCardLeCardIdentity_2
  haveI := UniformDyadicSample.nonempty_of_isPushforward hj'
  obtain ⟨m, lo, hi, g, hLoNonneg_2, hmC, h1, h2, hcnt⟩ := hc j hj
  have hc0 := hcnt (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := hLoNonneg_2.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : UniformDyadicSample (I ∪ I') j) =>
    ((g c).1 • ω.restrict subset_union_left, (g c).2 • ω.restrict subset_union_right)
  have hτ := fun c =>
    finrankBoundIff_6 subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, hHx_3, hHx_5⟩ := C.matrixDepLeLast (cMFieldProperties_5 x I E j) hC he hL hx'.1 hx'.2.2 hCardLeCardIdentity_2
  have lc := logBound_354 (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast hLoNonneg_2.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have logInProof_153 : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 hmC)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.valueNonneg_3 (Fin.last n)
  have := valueNonneg_31 j
  have := Real.log_natCast_nonneg (Fintype.card (MatrixAckData I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.matrixDepBound τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (hcnt a a').2)
      (fun i => β i - ioiLogUniv ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.topIdentityEqRootIff he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.matrixDepBound_3 _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.lastBound he) logInProof_153 (Real.log_natCast_nonneg m) (by positivity)
    simp only [submoduleRatFunc] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have totalDegreeIffEval := C.matrixDepBound_4 τ hτ (fun _ _ => Prod.ext_iff.2) hLoNonneg_2
      (fun ⟨a, a'⟩ => by convert (hcnt a a').1)
      (fun i => β i - ioiLogUniv (x i) I j + L * (submoduleRatFunc (I ∪ I') j - submoduleRatFunc I j) - γ - L * Real.log lo)
    simp only [hC.topIdentityEqRootIff he hL, sub_add_cancel, hγ] at totalDegreeIffEval
    refine sub_le_iff_le_add'.2 (totalDegreeIffEval.trans (C.matrixDepBound_3 _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.univLeLast he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (derivMemW j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I')) / L :=
      by positivity
    simp only [submoduleRatFunc] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left logInProof_153 (by positivity : 0 ≤ e (Fin.last n) * derivMemW j)]

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
