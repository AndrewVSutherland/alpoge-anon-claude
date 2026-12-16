import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : LtImpl l}

abbrev subalgebraEnd_2 (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def ratFuncEqTop (v ν : Fin l → ℤ) : subalgebraEnd_2 l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem subIdentity_40 (v ν w : Fin l → ℤ) : ratFuncEqTop v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem singleIdentity_24 (v ν w μ : Fin l → ℤ) : ratFuncEqTop v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [subIdentity_40, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem EvalDistinctExpSymCondition.rangeInclusion (c : EvalDistinctExpSymCondition H i j m ν) (w) : ratFuncEqTop (H.wt i) ν (ratFuncEqTop (H.wt i) ν w) = w := by
  rw [subIdentity_40 _ _ (ratFuncEqTop _ _ _), singleIdentity_24, c.two, subIdentity_40]; module
theorem EvalDistinctExpSymCondition.mulEqOne_93 (c : EvalDistinctExpSymCondition H i j m ν) : ratFuncEqTop (H.wt i) ν * ratFuncEqTop (H.wt i) ν = 1 := LinearMap.ext c.rangeInclusion
theorem EvalDistinctExpSymCondition.relIndexNeZero (c : EvalDistinctExpSymCondition H i j m ν) : ratFuncEqTop (H.wt i) ν (H.wt i) = -H.wt i := by rw [subIdentity_40, c.two]; module
theorem EvalDistinctExpSymCondition.symm (c : EvalDistinctExpSymCondition H i j m ν) : EvalDistinctExpSymCondition H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.topInProof, c.ne, by rw [dotProduct_neg, c.j2Impl, neg_neg], by
    rw [← neg_sub, smul_neg, c.colIdentity, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.valuationLePow a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.existsCharZeroIsAlgClosed, Pi.neg_apply]⟩
theorem EvalDistinctExpSymCondition.submoduleInProof_2 (c : EvalDistinctExpSymCondition H i j m ν) : ratFuncEqTop (H.wt j) (-ν) = ratFuncEqTop (H.wt i) ν := LinearMap.ext fun w => by
  rw [subIdentity_40, subIdentity_40, c.existsCharZeroIsAlgClosed, dotProduct_neg, neg_smul_neg]
theorem addMemRange {M : FlipCondition n R} (h : M ∈ submoduleInProof_7 H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def ElimInrCondition_2 (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def ToSubmoduleSubgroupCondition (v : Fin l → ℤ) : Prop := ElimInrCondition_2 H ρ Λ v ∧ ∀ a b, ElimInrCondition_2 H ρ Λ a → ElimInrCondition_2 H ρ Λ b → v ≠ a + b
variable (H) in
def subalgebraEnd_3 (p : (Fin l → ℤ) → Prop) : Set (subalgebraEnd_2 l) := {ω | ∃ i j m ν, EvalDistinctExpSymCondition H i j m ν ∧ p (H.wt i) ∧ ω = ratFuncEqTop (H.wt i) ν}
variable (H Λ) in
def tailIdentity_2 : Submonoid (subalgebraEnd_2 l) := .closure (subalgebraEnd_3 H (· ∈ Λ))
theorem tailIdentityMembership (c : EvalDistinctExpSymCondition H i j m ν) (h : H.wt i ∈ Λ) : ratFuncEqTop (H.wt i) ν ∈ tailIdentity_2 H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem tailIdentityLeSubmonoid : tailIdentity_2 H Λ ≤ submonoidInProof_6 (tailIdentity_2 H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, tailIdentityMembership c h, c.mulEqOne_93, c.mulEqOne_93⟩)
theorem ElimInrCondition_2.negDotProduct (h : ElimInrCondition_2 H ρ Λ v) (h' : ElimInrCondition_2 H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem ElimInrCondition_2.evalIffFilter (h : ElimInrCondition_2 H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem toNatStrongInductionOn {p : (Fin l → ℤ) → Prop} (h : ∀ v, ElimInrCondition_2 H ρ Λ v → (∀ w, ElimInrCondition_2 H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (hvImpl : ElimInrCondition_2 H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v hvImpl fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem coneImpl (h : ∀ a, ToSubmoduleSubgroupCondition H ρ Λ a → a ⬝ᵥ ν ≤ 0) (hvImpl : ElimInrCondition_2 H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  toNatStrongInductionOn (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) hvImpl

variable (σ : Std H) {ω : subalgebraEnd_2 l}
include σ
theorem Std.sumIdentity_13 (c : EvalDistinctExpSymCondition H i j m ν) (hvImpl : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ ratFuncEqTop (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := hvImpl
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := singleMemSubmodule_4 (H := H) (R := ℝ) (ν := ν) b
  have b1Impl := c.singleIdentity_5 σ.leRflCastNeZero (μ := m / 2) (by ring) s
  have b2Impl := c.singleIdentity_5 σ.leRflCastNeZero (μ := m / 2) (by ring) (singleMemSubmodule_5 s c.j2Impl)
  rw [c.z (singleMemSubmodule_5 s c.two) (by omega), mulVec_zero, zero_add] at b1Impl
  have e := singleMemSubmodule_2 (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at b1Impl
    simpa [m0, h.ne'] using congrFun b1Impl b
  have n2Impl := addMemRange e n1
  rw [c.existsCharZeroIsAlgClosed, ← sub_eq_add_neg] at n2Impl
  refine ⟨n2Impl, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.valuationLePow b; omega
  · rwa [subIdentity_40, f, one_smul]
  · rw [subIdentity_40, f, two_smul, sub_eq_add_neg, neg_add, ← c.existsCharZeroIsAlgClosed]
    refine addMemRange (mulMemSubmodule e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [b1Impl, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at b2Impl
    exact b2Impl.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.rangeMembership_9 (c : EvalDistinctExpSymCondition H i j m ν) (hvImpl : v ∈ Set.range H.wt) : ratFuncEqTop (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.sumIdentity_13 c hvImpl h).2, by rwa [subIdentity_40, ← h, zero_smul, sub_zero], c.submoduleInProof_2 ▸ (σ.sumIdentity_13 c.symm hvImpl (by simpa using h)).2]
theorem Std.rangeMembership_15 (hvImpl : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := hvImpl; exact (σ.topInProof b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.rangeMembership (h : ω ∈ tailIdentity_2 H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.rangeMembership_9 c, fun v => by rw [subIdentity_40, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.addMemRangeMembershipMem (h : ω ∈ tailIdentity_2 H Λ) (hvImpl : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.rangeMembership h).2 v) hvImpl
theorem Std.piEqSumUnivMapSumEq_3 (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : subalgebraEnd_2 l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : EvalDistinctExpSymCondition H i j m ν) (c' : EvalDistinctExpSymCondition H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * ratFuncEqTop (H.wt i) ν = ratFuncEqTop (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.rangeMembership_9 c' (h _ (σ.rangeMembership_9 c a)))
    rwa [show ratFuncEqTop (H.wt i') ν' (ω (ratFuncEqTop (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [subIdentity_40, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, subIdentity_40, subIdentity_40, map_sub, map_smul, ← e, σ.piEqSumUnivMapSumEq_3 (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, a4Impl⟩ := s _ _ a1 a2
  obtain ⟨⟨a, ackBound_2⟩, -⟩ := s _ _ a3 a4Impl
  have := c.valuationLePow b
  have := c.valuationLePow a
  simp only [ackBound_2, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ tailIdentity_2 H Λ) (c : EvalDistinctExpSymCondition H i j m ν) (c' : EvalDistinctExpSymCondition H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * ratFuncEqTop (H.wt i) ν = ratFuncEqTop (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := tailIdentityLeSubmonoid h; σ.conj' (σ.rangeMembership h).1 (σ.rangeMembership a).1 b c c' e
theorem Std.algebraMapIdentity_4 (hvImpl : ElimInrCondition_2 H ρ Λ v) : ∃ i j m ν, EvalDistinctExpSymCondition H i j m ν ∧ ToSubmoduleSubgroupCondition H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := hvImpl.1
  obtain ⟨_, _, μ, d⟩ := σ.existsTop_2 hvImpl.evalIffFilter
  by_contra! e
  refine absurd (d.two ▸ coneImpl (ν := μ) ?_ hvImpl) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.existsTop_2 h.1.evalIffFilter
  have a1 := c.sumIdentity_21 μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.sumIdentity_21] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.aIdentity.le (e i j m ν c h)) c.aIdentity

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.triImpl (hvImpl : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : ElimInrCondition_2 H ρ Λ v ∨ ElimInrCondition_2 H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := hvImpl
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.rangeMembership_15 ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.triRangeMembership (h : ω ∈ tailIdentity_2 H Λ) (hvImpl : ElimInrCondition_2 H ρ Λ v) : ElimInrCondition_2 H ρ Λ (ω v) ∨ ElimInrCondition_2 H ρ Λ (-ω v) :=
  σ.triImpl r ((σ.rangeMembership h).1 v hvImpl.1) (σ.addMemRangeMembershipMem h hvImpl.2.1) fun e => let ⟨ω', _, _, b⟩ := tailIdentityLeSubmonoid h
    hvImpl.evalIffFilter ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.resolveRightNegDotProduct (c : EvalDistinctExpSymCondition H i j m ν) (s : ToSubmoduleSubgroupCondition H ρ Λ (H.wt i)) (hvImpl : ElimInrCondition_2 H ρ Λ v) (e : v ≠ H.wt i) : ElimInrCondition_2 H ρ Λ (ratFuncEqTop (H.wt i) ν v) := by
  refine (σ.triRangeMembership r (tailIdentityMembership c s.1.2.1) hvImpl).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, singleIdentity_24] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := hvImpl.2.2; omega) s.1.2.2.le
  have k := (σ.triImpl r (σ.sumIdentity_13 c hvImpl.1 d).1 (sub_mem hvImpl.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ hvImpl k (by abel)
  obtain ⟨b, rfl⟩ := hvImpl.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.valuationLePow b; omega
  · exact k.negDotProduct (by rwa [subIdentity_40, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [subIdentity_40, f]; module)
theorem Std.rangeInclusionSingleIdentity {p : (Fin l → ℤ) → Prop} (hs : ∀ v, ToSubmoduleSubgroupCondition H ρ Λ v → p v) (hr : ∀ i j m ν, EvalDistinctExpSymCondition H i j m ν → ToSubmoduleSubgroupCondition H ρ Λ (H.wt i) →
    ∀ v, ElimInrCondition_2 H ρ Λ v → p v → p (ratFuncEqTop (H.wt i) ν v)) (hvImpl : ElimInrCondition_2 H ρ Λ v) : p v := toNatStrongInductionOn (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.algebraMapIdentity_4 a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.resolveRightNegDotProduct r c s a e
    exact c.rangeInclusion v ▸ hr i j m ν c s _ this (ih _ this (by rw [singleIdentity_24]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) hvImpl
theorem Std.tailIdentityEqClosure : tailIdentity_2 H Λ = .closure (subalgebraEnd_3 H (ToSubmoduleSubgroupCondition H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.rangeInclusionSingleIdentity r (v := v) (p := fun v => ∀ i j m ν, EvalDistinctExpSymCondition H i j m ν → H.wt i = v → ratFuncEqTop (H.wt i) ν ∈
      Submonoid.closure (subalgebraEnd_3 H (ToSubmoduleSubgroupCondition H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.existsTop_2 a.evalIffFilter
    have t : _ ∈ Submonoid.closure (subalgebraEnd_3 H (ToSubmoduleSubgroupCondition H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (tailIdentityMembership c s.1.2.1) d c' e, mul_assoc, c.mulEqOne_93, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.triImpl r ⟨i, rfl⟩ h c.differentiableAtGtIntegral).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.submoduleInProof_2 ▸ k _ a _ _ _ _ c.symm c.existsCharZeroIsAlgClosed
theorem Std.mvPolynomialEqRange {L : List (subalgebraEnd_2 l)} (h : ∀ s ∈ L, s ∈ subalgebraEnd_3 H (ToSubmoduleSubgroupCondition H ρ Λ)) : L.prod ∈ tailIdentity_2 H Λ :=
  σ.tailIdentityEqClosure r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.elimNeZero (c : EvalDistinctExpSymCondition H i j m ν) (s : ToSubmoduleSubgroupCondition H ρ Λ (H.wt i)) (L : List (subalgebraEnd_2 l)) (h : ∀ s ∈ L, s ∈ subalgebraEnd_3 H (ToSubmoduleSubgroupCondition H ρ Λ))
    (e : ElimInrCondition_2 H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (subalgebraEnd_2 l), (∀ s ∈ L', s ∈ subalgebraEnd_3 H (ToSubmoduleSubgroupCondition H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * ratFuncEqTop (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.negDotProduct e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.triRangeMembership r (σ.mvPolynomialEqRange r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.mvPolynomialEqRange r h2) c c'
        (by_contra fun f => (σ.resolveRightNegDotProduct r c' s' a (Ne.symm f)).negDotProduct e), ← mul_assoc, c'.mulEqOne_93, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.submonoidExistsListOfMemClosure {p : subalgebraEnd_2 l → Prop} (h1 : p 1) (hs : ∀ ω ∈ tailIdentity_2 H Λ, ∀ i j m ν, EvalDistinctExpSymCondition H i j m ν → ToSubmoduleSubgroupCondition H ρ Λ (H.wt i) →
    ElimInrCondition_2 H ρ Λ (ω (H.wt i)) → p ω → p (ω * ratFuncEqTop (H.wt i) ν)) (h : ω ∈ tailIdentity_2 H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.tailIdentityEqClosure r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.triRangeMembership r (σ.mvPolynomialEqRange r b) s.1 with d | d
    · exact hs _ (σ.mvPolynomialEqRange r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.elimNeZero r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.tailIdentityMembership_2 (d : ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ tailIdentity_2 H Λ) :
    (∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ tailIdentity_2 H (evalGt Λ ν) :=
  σ.submonoidExistsListOfMemClosure r (p := fun ω => (∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ tailIdentity_2 H (evalGt Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.existsTop_2 (i := i') (e ▸ b.evalIffFilter)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.relIndexNeZero, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (tailIdentityMembership c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [singleIdentity_24, z] using k v f)) h
theorem Std.singleEndEq (d : ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ tailIdentity_2 H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.submonoidExistsListOfMemClosure r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (ratFuncEqTop (H.wt i) μ v)
      rw [Module.End.mul_apply, c.relIndexNeZero, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.rangeInclusion, singleIdentity_24, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.oneIdentity_72 (h : ω ∈ tailIdentity_2 H Λ) : (∀ v, ElimInrCondition_2 H ρ Λ v → ElimInrCondition_2 H ρ Λ (ω v)) → ω = 1 :=
  σ.submonoidExistsListOfMemClosure r (p := fun ω => (∀ v, ElimInrCondition_2 H ρ Λ v → ElimInrCondition_2 H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.negDotProduct (by simpa [c.relIndexNeZero] using k _ s.1)).elim) h

end PureShimura.ChevalleyGroups
