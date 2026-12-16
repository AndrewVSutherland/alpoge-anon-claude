module

public import P.Framework.GaussianModelRealization.PartitionPaths.UniformDyadicSamples
import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr
import P.Framework.GaussianModelRealization.PartitionPaths.LogLePow

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {I I' J : Finset BinaryIndex} {j : ℕ}

def UniformDyadicSample.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : UniformDyadicSample J j) : UniformDyadicSample I j × UniformDyadicSample I' j :=
  (ω.restrict h, ω.restrict h')

theorem UniformDyadicSample.injectiveInProof_25 (h : I ⊆ J) (h' : I' ⊆ J) (hJImpl : J ⊆ I ∪ I') :
    Function.Injective (UniformDyadicSample.split h h' : UniformDyadicSample J j → _) := by
  intro ω ω' e
  simp only [UniformDyadicSample.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (hJImpl n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem UniformDyadicSample.labIff {Y : SamplePartition BinaryIndex} {ω ω' : UniformDyadicSample I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extendByZero I (ω.1 i)) (extendByZero I (ω'.1 i)) := by
  simp only [funext_iff, UniformDyadicSample.lab, idealInclusion, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem UniformDyadicSample.labIffFinrankBound (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I')
    (ω ω' : UniformDyadicSample J j) :
    ω.lab (Y ⊓ Y') = ω'.lab (Y ⊓ Y') ↔
      (ω.restrict h).lab Y = (ω'.restrict h).lab Y ∧ (ω.restrict h').lab Y' = (ω'.restrict h').lab Y' := by
  rw [← UniformDyadicSample.labIffFinrankBound_2 h hY, ← UniformDyadicSample.labIffFinrankBound_2 h' hY']
  simp only [UniformDyadicSample.labIff, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem univImage_17 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I)
    (hY' : Y'.IsSupportedOn I') :
    #(univ.image (UniformDyadicSample.lab (Y ⊓ Y') : UniformDyadicSample J j → OnePointZModCondition J j)) ≤
      #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) *
        #(univ.image (UniformDyadicSample.lab Y' : UniformDyadicSample I' j → OnePointZModCondition I' j)) := by
  let P := fun ω : UniformDyadicSample J j => ((ω.restrict h).lab Y, (ω.restrict h').lab Y')
  have hP : Function.FactorsThrough (UniformDyadicSample.lab (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (UniformDyadicSample.labIffFinrankBound h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (UniformDyadicSample.lab (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem univImage_18 (hj : #I ≤ j) (Y : SamplePartition BinaryIndex) :
    (0 : ℝ) < #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) := by
  obtain ⟨ω⟩ := UniformDyadicSample.nonempty_of_isPushforward hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem subringLeLogUniv (I I' : Finset BinaryIndex) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : SamplePartition BinaryIndex, Y.IsSupportedOn I → Y'.IsSupportedOn I' →
      logUniv_2 (Y ⊓ Y') (I ∪ I') j ≤ logUniv_2 Y I j + logUniv_2 Y' I' j ∧
      logUniv_2 Y I j + logUniv_2 Y' I' j ≤ logUniv_2 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := elimInrBound I
  obtain ⟨C₂, h₂⟩ := elimInrBound I'
  obtain ⟨C₃, h₃⟩ := elimInrBound (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j hJImpl Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans hJImpl
  have hI' := (card_le_card subset_union_right).trans hJImpl
  refine ⟨?_, ?_⟩
  · have := univImage_17 (j := j) subset_union_left subset_union_right hY hY'
    unfold logUniv_2
    rw [← Real.log_mul (univImage_18 hI Y).ne' (univImage_18 hI' Y').ne']
    exact Real.log_le_log (univImage_18 hJImpl _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j hJImpl)
    rw [unionEqAdd_2 hd hY hY', mul_add] at a₃
    linarith

private theorem logUnivIdentity_2 : logUniv_2 (coordinatePartition I) I j = submoduleRatFunc I j := by
  have inj : Function.Injective (UniformDyadicSample.lab (coordinatePartition I) : UniformDyadicSample I j → OnePointZModCondition I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => extendByZero I (ω.1 i) n) = fun n : I => extendByZero I (ω'.1 i) n :=
      UniformDyadicSample.labIff.1 e i
    simpa [extendByZero] using congrFun e' n
  rw [logUniv_2, submoduleRatFunc, card_image_of_injective _ inj, card_univ]

private theorem logUnivBound (hj : #I ≤ j) (Y : SamplePartition BinaryIndex) : logUniv_2 Y I j ≤ submoduleRatFunc I j :=
  Real.log_le_log (univImage_18 hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem cardStrictBound_11 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (UniformDyadicSample I j) := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  exact_mod_cast Fintype.card_pos

private theorem cardBound_89 : Fintype.card (UniformDyadicSample I j) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem addLeCard_11 (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (UniformDyadicSample (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := subringLeLogUniv I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have hJImpl : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans hJImpl
  have hI' := (card_le_card subset_union_right).trans hJImpl
  have key := (hC j hJImpl (coordinatePartition I) (coordinatePartition I') le_rfl le_rfl).2
  rw [logUnivIdentity_2, logUnivIdentity_2] at key
  have hle := logUnivBound hJImpl (coordinatePartition I ⊓ coordinatePartition I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hSubsetAdjoinIdentity : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := cardStrictBound_11 hJImpl
  rw [← Real.log_le_log_iff (mul_pos (cardStrictBound_11 hI) (cardStrictBound_11 hI')) (by positivity),
    Real.log_mul (cardStrictBound_11 hI).ne' (cardStrictBound_11 hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold submoduleRatFunc at key hle
  linarith

open Classical in
theorem equivLtCard (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (hJImpl : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (UniformDyadicSample J j) ≤
        lo * (Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j)) ∧
      (hi : ℝ) * (Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (UniformDyadicSample J j) ∧
      ∀ (a : UniformDyadicSample I j) (a' : UniformDyadicSample I' j),
        #{c | ∃ ω : UniformDyadicSample J j, ((g c).1 • ω.restrict h, (g c).2 • ω.restrict h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm hJImpl (union_subset h h')
  obtain ⟨c, hc⟩ := addLeCard_11 hd
  set D := Fintype.card (MatrixAckData I) * Fintype.card (MatrixAckData I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have hDisjointIdentity : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans hDisjointIdentity
  have hI' := (card_le_card subset_union_right).trans hDisjointIdentity
  have hW := cardStrictBound_11 hDisjointIdentity
  set N : ℝ := Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j)
  have hN : 0 < N := mul_pos (cardStrictBound_11 hI) (cardStrictBound_11 hI')
  set p : ℝ := Fintype.card (UniformDyadicSample (I ∪ I') j) / N
  have coprimeCard : p * N = Fintype.card (UniformDyadicSample (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have transcendentalZMod : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (cardBound_89 (I := I) (j := j))
      (cardBound_89 (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := ExistsSmulEqAbsExpSubOneSubIdLeTheory.logLePow_23 hk hN transcendentalZMod hp
  push_cast at hm
  obtain ⟨g, hg⟩ := ExistsSmulEqAbsExpSubOneSubIdLeTheory.iccMembership_5 (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨UniformDyadicSample.split h h', UniformDyadicSample.injectiveInProof_25 h h' hJImpl⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact coprimeCard) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have hq0Impl : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) hq0Impl), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← coprimeCard]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) hq0Impl.le)) hN.le
      _ = _ := by rw [hq, ← coprimeCard]; ring
  · simpa [UniformDyadicSample.split] using hg (a, a')

end ArithmeticProofFramework.FlatRealization
