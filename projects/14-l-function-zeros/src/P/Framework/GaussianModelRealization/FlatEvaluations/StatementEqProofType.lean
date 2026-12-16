module

public import P.Framework.GaussianModelRealization.PartitionPaths.AntitoneCastSucc
public import P.Framework.GaussianModelRealization.FlatEvaluations.ComapSubmodule
public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
variable {I : Finset BinaryIndex} {j : ℕ}

structure CMFieldPropertiesLogCastSuccFinSum (c : MatrixElimInrMonoAntitoneData I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : UniformDyadicSample I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logUniv_2 (c.Y i.castSucc) I j - logUniv_2 (c.Y i.succ) I j
  lab : ∀ m ω ω', ω.lab (c.Y m) = ω'.lab (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendstoGtAtTop_86 (I : Finset BinaryIndex) (Y : SamplePartition BinaryIndex) :
    Tendsto (fun j => logUniv_2 Y I j / 2 ^ j) atTop (𝓝 (partitionEntropy I Y)) := by
  obtain ⟨C, hC⟩ := elimInrBound I
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : logUniv_2 Y I j / 2 ^ j - partitionEntropy I Y = (logUniv_2 Y I j - 2 ^ j * partitionEntropy I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem tendstoGtLog_7 (c : MatrixElimInrMonoAntitoneData I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (CMFieldPropertiesLogCastSuccFinSum c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (CMFieldPropertiesLogCastSuccFinSum c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := derivationIdentity hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((tendstoGtAtTop_86 I (c.Y i.castSucc)).sub (tendstoGtAtTop_86 I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem mulEqZero_9 {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlane) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem mulMemConvexHull {S : Set EuclideanPlane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with hb0Impl | hb0Impl
  · obtain rfl : a = 0 := le_antisymm (hb0Impl ▸ hab) ha
    rw [mulEqZero_9 rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha hb0Impl.le, div_le_one_of_le₀ hab hb0Impl.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace CMFieldPropertiesLogCastSuccFinSum
variable {c : MatrixElimInrMonoAntitoneData I} {n : Fin c.q → ℕ} (R : CMFieldPropertiesLogCastSuccFinSum c j n) {x : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ}
include R

theorem castSuccIdentity_6 (m : Fin (c.q + 1)) :
    logUniv_2 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, logUnivEqZero]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show logUniv_2 (c.Y k.castSucc) I j = logUniv_2 (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem logIdentity_46 (h : c.PrimesPminLogPminData x ξ) : ioiLogUniv x I j = derivMemW j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      logUniv_2 (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.castSuccIdentity_6]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [ioiLogUniv, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem comapSubmodule_15 (h : c.PrimesPminLogPminData x ξ) (hx : x.IsFinitelySupportedFiltration) : ((hend n j ξ).comapSubmodule R.e).ZXCondition (cMFieldProperties_2 I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ singleIdentity_5 x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.eMembership_2 (singleIdentity_16 hx))
  refine ((recGt_5 n j ξ).comapSubmodule R.e).evalDistinct (recGt_2 I j x (singleIdentity_5 x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (mulEqZero_9 h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(derivMemW j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -ioiLogUniv x I j
    rw [R.logIdentity_46 h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (mulEqZero_9 h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((singleIdentity_16 hx).1 _ hm)
        refine (R.lab m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem comapSubmodule_11 (h : c.PrimesPminLogPminData x ξ) : (cMFieldProperties_2 I j x).LabConvexHullCondition ((hend n j ξ).comapSubmodule R.e) := by
  classical
  have hb := eInclusion h.univStrictBound
  let M : singleIdentity_5 x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let lab : ∀ p, UniformDyadicSample I j → M p := fun p ω => some (R.e ω p.2)
  let q : singleIdentity_5 x × Fin c.q → EuclideanPlane := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * derivMemW j, 0]
  refine ⟨singleIdentity_5 x × Fin c.q, inferInstance, M, inferInstance, lab, q, ?_, fun p => ?_⟩
  · refine (recGt_2 I j x (singleIdentity_5 x)).evalDistinct (((recGt_5 n j ξ).comapSubmodule R.e).labGtRec M lab q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * derivMemW j, 0] : EuclideanPlane) = !₂[ξ i * derivMemW j, 0]
        rw [min_self]
    · show -ioiLogUniv x I j ≤ -(derivMemW j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.logIdentity_46 h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.lab (x t) = ω'.lab (x t)
        rw [hm, R.lab]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * derivMemW j, 0] : EuclideanPlane) = !₂[t * derivMemW j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact mulMemConvexHull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((recGt_5 n j ξ).comapSubmodule R.e).xIdentity_48 hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem statement_eq_proof_type (h : c.PrimesPminLogPminData x ξ) (hx : x.IsFinitelySupportedFiltration) : ReadCondition (cMFieldProperties_2 I j x) ((hend n j ξ).comapSubmodule R.e) := by
  exact ⟨R.comapSubmodule_11 h, (R.comapSubmodule_15 h hx).emptyElim⟩

end CMFieldPropertiesLogCastSuccFinSum

section glue
variable {q q' : ℕ}

def linearIndependentIdentity {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem finSumFinEquivEqElim {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    linearIndependentIdentity f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [linearIndependentIdentity]

theorem finSumFinEquivSurjectiveEq (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • linearIndependentIdentity f g = linearIndependentIdentity (y • f) (y • g) := by
  funext i
  simp only [linearIndependentIdentity, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sumEqFinSumFinEquiv (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def equivSumPiEquivProdPi : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (linearIndependentIdentity n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem elimIff_7 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    equivSumPiEquivProdPi n n' ω i = equivSumPiEquivProdPi n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem eqvComapSubmodule (j : ℕ) (ξ : Fin q → ℝ) (finiteIndexInProof : Fin q' → ℝ) :
    ((hend n j ξ).mul (hend n' j finiteIndexInProof)).Eqv
      ((hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule (equivSumPiEquivProdPi n n')) := by
  have hd := (recGt_5 n j ξ).mul (recGt_5 n' j finiteIndexInProof)
  have hg := (recGt_5 (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule (equivSumPiEquivProdPi n n')
  have finsuppStrictBound : ((hend n j ξ).mul (hend n' j finiteIndexInProof)).finsuppStrictBound =
      ((hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule (equivSumPiEquivProdPi n n')).finsuppStrictBound := by
    simp only [hend, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule, sumEqFinSumFinEquiv, finSumFinEquivEqElim, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[linearIndependentIdentity ξ finiteIndexInProof (finSumFinEquiv p) * derivMemW j, 0] : EuclideanPlane) =
      !₂[Sum.elim ξ finiteIndexInProof p * derivMemW j, 0] := fun p => by rw [finSumFinEquivEqElim]
  have g : ∀ p ω ω', equivSumPiEquivProdPi n n' ω (finSumFinEquiv p) = equivSumPiEquivProdPi n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [elimIff_7, Equiv.symm_apply_apply]
  refine ⟨hd.evalDistinct hg ?_ finsuppStrictBound.le ?_, hg.evalDistinct hd ?_ finsuppStrictBound.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((equivSumPiEquivProdPi n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((equivSumPiEquivProdPi n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (equivSumPiEquivProdPi n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem CMFieldPropertiesLogCastSuccFinSum.existsComapSubmoduleProdCongr {I' : Finset BinaryIndex} {c : MatrixElimInrMonoAntitoneData I} {c' : MatrixElimInrMonoAntitoneData I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : CMFieldPropertiesLogCastSuccFinSum c j n) (R' : CMFieldPropertiesLogCastSuccFinSum c' j n') {x x' : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ} {finiteIndexInProof : Fin c'.q → ℝ}
    (h : c.PrimesPminLogPminData x ξ) (h' : c'.PrimesPminLogPminData x' finiteIndexInProof) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ e, ReadCondition ((cMFieldProperties_2 I j x).mul (cMFieldProperties_2 I' j x')) e ∧
      ReadCondition e ((hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule
        ((R.e.prodCongr R'.e).trans (equivSumPiEquivProdPi n n'))) := by
  refine ⟨_, (R.statement_eq_proof_type h hx).mul (R'.statement_eq_proof_type h' hx'), ?_⟩
  have H := eqvComapSubmodule n n' j ξ finiteIndexInProof
  exact ⟨(H.1.comapSubmodule (Prod.map R.e R'.e)).emptyElim, (H.2.comapSubmodule (Prod.map R.e R'.e)).emptyElim⟩

end ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
