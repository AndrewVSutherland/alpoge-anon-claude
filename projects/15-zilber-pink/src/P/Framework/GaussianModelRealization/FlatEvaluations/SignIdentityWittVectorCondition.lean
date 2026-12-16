module

public import P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
public import P.Framework.GaussianModelRealization.FlatEvaluations.RbCat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def cMFieldProperties_8 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : UniformDyadicSample (I ∪ I') j) : UniformDyadicSample I j × UniformDyadicSample I' j :=
  ((g c).1 • ω.restrict subset_union_left, (g c).2 • ω.restrict subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem injectiveCMFieldProperties_2 (c : Fin m) :
    Function.Injective (cMFieldProperties_8 g c : UniformDyadicSample (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [cMFieldProperties_8, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact UniformDyadicSample.injectiveInProof_25 subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem labIff_2 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : SamplePartition BinaryIndex) (ω ω' : UniformDyadicSample I j) :
    (σ • ω).lab Y = (σ • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [UniformDyadicSample.labIdentity_9, UniformDyadicSample.labIdentity_9]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem labIff_4 (hx : TagCondition I x) (hx' : TagCondition I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : UniformDyadicSample (I ∪ I') j) : ω.lab (x.add x' e) = ω'.lab (x.add x' e) ↔
      (cMFieldProperties_8 g c ω).1.lab (x e) = (cMFieldProperties_8 g c ω').1.lab (x e) ∧
      (cMFieldProperties_8 g c ω).2.lab (x' e) = (cMFieldProperties_8 g c ω').2.lab (x' e) := by
  rw [iteEqRightNotGeEq_2 he,
    UniformDyadicSample.labIffFinrankBound subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [cMFieldProperties_8, labIff_2]

def weierstrassPIdentity (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * derivMemW j, 0]

structure SignIdentityWittVectorCondition (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : PartitionPath BinaryIndex) : Prop where
  on : TagCondition I x
  hcovInProof : TagCondition I' x'
  sub : singleIdentity_5 x ⊆ E
  sub' : singleIdentity_5 x' ⊆ E
  sub_add : singleIdentity_5 (x.add x') ⊆ E

private theorem mulLeMulOfNonnegRightValuePos (hx : x.IsFinitelySupportedFiltration) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    CondSuccCondition (R * derivMemW j) (cMFieldProperties_3 I j x E) (cMFieldProperties_2 I j x) :=
  existsLabCMFieldProperties hx (singleIdentity_16 hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (valuePos_10 j).le

private theorem idealMembershipLeMul_2 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (cMFieldProperties_3 I j x E).idealMembership ≤ R * derivMemW j :=
  mulBoundInProof_110 hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem idealMembershipLeMul (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((cMFieldProperties_3 I j x E).mul (cMFieldProperties_3 I' j x' E)).idealMembership ≤ R * derivMemW j := by
  rw [mvPolynomialMatrix.maxIdentity_4]
  exact max_le (idealMembershipLeMul_2 hR hE) (idealMembershipLeMul_2 hR hE)

private theorem subLeRfl (h : SignIdentityWittVectorCondition I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (UniformDyadicSample I j × UniformDyadicSample I' j) × Fin n → UniformDyadicSample (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, cMFieldProperties_8 g (φ β).2 (φ β).1 = β.1)
    (hδ : |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ δ) (c : ℝ) :
    ElimConditionIdealMembership φ (Fin m) (weierstrassPIdentity E j) δ (R * derivMemW j) (((cMFieldProperties_2 I j x).mul (cMFieldProperties_2 I' j x')).up c)
      ((cMFieldProperties_2 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (mvPolynomialMatrix.ZXCondition.mul (detLogEvalDistinct h.sub) (detLogEvalDistinct h.sub')).up le_rfl,
    elimCondition_7 hφ (fun β => (φ β).2) _ (((recGt_2 ..).mul (recGt_2 ..)).up c)
      ((recGt_2 ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (mulLeMulOfNonnegRightValuePos ⟨_, (TagCondition.add h.on h.hcovInProof).2⟩ hE).up c, idealMembershipLeMul hR hE,
    idealMembershipLeMul_2 (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (labIff_4 (g := g) h.on h.hcovInProof (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.mul, cMFieldProperties_3]; linarith [(abs_le.1 hδ).2]

private theorem subAddLeRfl (h : SignIdentityWittVectorCondition I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : UniformDyadicSample (I ∪ I') j × Fin m → (UniformDyadicSample I j × UniformDyadicSample I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = cMFieldProperties_8 g β.2 β.1)
    (hδ : |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ δ) (c : ℝ) :
    ElimConditionIdealMembership φ (Fin m) (weierstrassPIdentity E j) δ (R * derivMemW j) ((cMFieldProperties_2 (I ∪ I') j (x.add x')).up c)
      (((cMFieldProperties_2 I j x).mul (cMFieldProperties_2 I' j x')).up c) := by
  refine ⟨_, _, (detLogEvalDistinct h.sub_add).up le_rfl,
    elimCondition_7 hφ (fun β => β.2) _ ((recGt_2 ..).up c)
      (((recGt_2 ..).mul (recGt_2 ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((mulLeMulOfNonnegRightValuePos ⟨_, h.on.2⟩ hE).mul (mulLeMulOfNonnegRightValuePos ⟨_, h.hcovInProof.2⟩ hE)).up c,
    idealMembershipLeMul_2 (I := I ∪ I') (x := x.add x') hR hE, idealMembershipLeMul hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.lab (x e) = (φ β').1.1.lab (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.lab (x' e) = (φ β').1.2.lab (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (labIff_4 (g := g) h.on h.hcovInProof (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.mul, cMFieldProperties_3]; linarith [(abs_le.1 hδ).1]

private theorem addBound_368 (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → PartitionPath BinaryIndex × PartitionPath BinaryIndex) (hz : ∀ i, TagCondition I (z i).1 ∧ TagCondition I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, SignIdentityWittVectorCondition I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |ioiLogUniv ((z i).1.add (z i).2) (I ∪ I') j - (ioiLogUniv (z i).1 I j + ioiLogUniv (z i).2 I' j)| ≤
          C * (derivMemW j * (j + 1)) := by
  classical
  choose C hC using fun i => unionBound hd (hz i).1 (hz i).2
  let B i := singleIdentity_5 (z i).1 ∪ singleIdentity_5 (z i).2 ∪ singleIdentity_5 ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (valuePos_10 j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact ePosInProof he

private theorem logBound_45 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem logLeAdd_7 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem supportBound_4 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (derivMemW j * (j + 1))) +
      2 * Real.pi * (R * derivMemW j) * (C' * (j + 1)) + 14 * (R * derivMemW j) * L) ≤ η := by
  have hw := tendstoGtAtTop_48
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (derivMemW j * (j + 1))) +
      2 * Real.pi * R * C' * (derivMemW j * (j + 1)) + 14 * R * L * derivMemW j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tendstoAtTop_2.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem atTopInProof_2 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2) (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (adjoinIdentity 1 (fun k => (cMFieldProperties_2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cMFieldProperties_2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjoinIdentity 1 (fun k => ((cMFieldProperties_2 I j (b k).c.1).mul (cMFieldProperties_2 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cMFieldProperties_2 I j (a i).c.1).mul (cMFieldProperties_2 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    addBound_368 hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := equivLtCard subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [supportBound_4 hη hhi C R C₂ L, supportBound_4 hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j hAlgebraMapEqJInv hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, hLoNonneg_2, hm, hclImpl, hch, hS⟩ := hC₂ j hj
  have hCardLeCardIdentity : #(I ∪ I') ≤ j := by omega
  have := UniformDyadicSample.nonempty_of_isPushforward ((card_le_card (subset_union_left (s₂ := I'))).trans hCardLeCardIdentity)
  have := UniformDyadicSample.nonempty_of_isPushforward ((card_le_card (subset_union_right (s₁ := I))).trans hCardLeCardIdentity)
  have := UniformDyadicSample.nonempty_of_isPushforward hCardLeCardIdentity
  let S : UniformDyadicSample I j × UniformDyadicSample I' j → Finset (Fin m') := fun y => {c | ∃ ω, cMFieldProperties_8 g c ω = y}
  have hValuationIdentity_2 : ∀ y c, c ∈ S y ↔ ∃ ω, cMFieldProperties_8 g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (UniformDyadicSample I j × UniformDyadicSample I' j) := inferInstance
  have hm0 : 0 < m' := hLoNonneg_2.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * derivMemW j := mul_nonneg hR (valuePos_10 j).le
  have hq : ∀ p, ‖weierstrassPIdentity E j p‖ ≤ R * derivMemW j := fun p => by
    rw [weierstrassPIdentity, normIdentity_14, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (valuePos_10 j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (valuePos_10 j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact logLeAdd_7 hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := injectiveIdentity_5 (cMFieldProperties_8 g) injectiveCMFieldProperties_2 S hValuationIdentity_2 fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, hLoNonneg_2.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (adjoinIdentityLeExp F hφ hR' hq
      (fun k => subAddLeRfl (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j hCardLeCardIdentity) (-(b k).h))
      (fun i => subAddLeRfl (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j hCardLeCardIdentity) (a i).h) m
      (logBound_45 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right hAlgebraMapEqJInv (kroneckerMapTraceEnd.valueNonneg_16 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := injectiveIdentity_6 (cMFieldProperties_8 g) S hValuationIdentity_2 fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, hLoNonneg_2⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (adjoinIdentityLeExp F hφ hR' hq
      (fun k => subLeRfl (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j hCardLeCardIdentity) (-(b k).h))
      (fun i => subLeRfl (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j hCardLeCardIdentity) (a i).h) m
      (logBound_45 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (kroneckerMapTraceEnd.valueNonneg_16 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hclImpl ⊢; linarith

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
