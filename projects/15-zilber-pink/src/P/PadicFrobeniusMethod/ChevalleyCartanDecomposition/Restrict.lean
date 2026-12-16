import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringFac
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ExistsLeNatAbs
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringDotProductNeg
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ Λ' : LtImpl l} {i j : Fin n} {m ε : ℤ} {β β' ν μ q : Fin l → ℤ}
variable (H Λ) in
def LstSubgroupCondition (β : Fin l → ℤ) : Prop := ∃ i j m, EvalDistinctExpSymCondition H i j m β ∧ H.wt i ∈ Λ
theorem LstSubgroupCondition.existsCharZeroIsAlgClosed (h : LstSubgroupCondition H Λ β) : LstSubgroupCondition H Λ (-β) := let ⟨i, j, m, c, k⟩ := h; ⟨j, i, m, c.symm, topMemRangeBound_2 c.topInProof k⟩
variable (H Λ) in
def addSubgroupInProof_2 : AddSubgroup (Fin l → ℤ) where
  carrier := {q | ∃ s : Multiset (Fin l → ℤ), (∀ β ∈ s, LstSubgroupCondition H Λ β) ∧ s.sum = q}
  zero_mem' := ⟨0, by simp, rfl⟩
  add_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, fun β h => (Multiset.mem_add.1 h).elim (a β) (c β), by rw [Multiset.sum_add, b, d]⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun β h => (a β h).existsCharZeroIsAlgClosed, by
    rw [Multiset.sum_map_neg', b]⟩
theorem LstSubgroupCondition.fderivEqZero (h : LstSubgroupCondition H Λ β) : β ∈ addSubgroupInProof_2 H Λ := ⟨{β}, fun _ k => Multiset.mem_singleton.1 k ▸ h, Multiset.sum_singleton β⟩
variable (σ : Std H)
include σ
theorem qEqZero_8 (h : ∑ a, (H.wt a ⬝ᵥ q) ^ 2 = 0) : q = 0 := funext fun k => by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h a (Finset.mem_univ a))
  rwa [e, single_one_dotProduct] at this
theorem qEqZero_10 (h : q ∈ addSubgroupInProof_2 H Λ) (k : ∀ i, H.wt i ∈ Λ → H.wt i ⬝ᵥ q = 0) : q = 0 := by
  obtain ⟨s, a, e⟩ := h
  suffices ∑ a, H.wt a ⬝ᵥ s.sum * H.wt a ⬝ᵥ q = 0 from qEqZero_8 σ (by simpa only [e, sq] using this)
  refine Multiset.sum_induction (fun y => ∑ a, H.wt a ⬝ᵥ y * H.wt a ⬝ᵥ q = 0) s (fun x y b c => by
    simp only [dotProduct_add, add_mul, Finset.sum_add_distrib, b, c, add_zero]) (by simp) fun β h => ?_
  obtain ⟨i, j, m, c, f⟩ := a β h
  have := c.sumIdentity_21 q
  rw [k i f, mul_zero] at this
  omega
theorem LstSubgroupCondition.ratFuncEqTop (c : EvalDistinctExpSymCondition H i j m β) (k : H.wt i ∈ Λ) (h : LstSubgroupCondition H Λ β') : LstSubgroupCondition H Λ (β' - (H.wt i ⬝ᵥ β') • β) := by
  obtain ⟨i', j', m', c', k'⟩ := h
  obtain ⟨a, e⟩ := σ.rangeMembership_9 c ⟨i', rfl⟩
  have a0 : H.wt a ≠ 0 := fun z => c'.differentiableAtGtIntegral (by rw [← c.rangeInclusion (H.wt i'), ← e, z, map_zero])
  obtain ⟨b, r, ν, d⟩ := σ.existsTop_2 a0
  refine ⟨a, b, r, ?_, e ▸ σ.addMemRangeMembershipMem (tailIdentityMembership c k) k'⟩
  convert d using 1
  refine dotProduct_eq _ _ fun v => ?_
  have := LinearMap.congr_fun (σ.conj (tailIdentityMembership c k) c' d e) (ChevalleyGroups.ratFuncEqTop (H.wt i) β v)
  rw [Module.End.mul_apply, Module.End.mul_apply, c.rangeInclusion, subIdentity_40 (H.wt i'), map_sub, map_smul, c.rangeInclusion, ← e, subIdentity_40 (H.wt a),
    sub_right_inj] at this
  rw [dotProduct_comm ν, ← smul_left_injective ℤ a0 this, singleIdentity_24, dotProduct_comm _ v, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, mul_comm]
theorem restrictImpl_2 (c : EvalDistinctExpSymCondition H i j m β) (k : H.wt i ∈ Λ) (h : LstSubgroupCondition H Λ β') (f : H.wt i ⬝ᵥ β' < 0) : β + β' = 0 ∨ LstSubgroupCondition H Λ (β + β') := by
  have a := LstSubgroupCondition.ratFuncEqTop σ c k h
  obtain ⟨i', j', m', c', k'⟩ := h
  have a' := LstSubgroupCondition.ratFuncEqTop σ c' k' ⟨i, j, m, c, k⟩
  have e := c.sumIdentity_21 β'
  have e' := c'.sumIdentity_21 β
  have p := c.aIdentity
  have p' := c'.aIdentity
  simp only [mul_comm (H.wt _ ⬝ᵥ β')] at e'
  obtain f1 | f1 : H.wt i ⬝ᵥ β' = -1 ∨ H.wt i ⬝ᵥ β' = -2 := by have := c'.valuationLePow i; omega
  · exact Or.inr (by simpa only [f1, neg_smul, one_smul, sub_neg_eq_add, add_comm] using a)
  obtain f2 | f2 : H.wt i' ⬝ᵥ β = -1 ∨ H.wt i' ⬝ᵥ β = -2 := by
    have := c.valuationLePow i'
    have : H.wt i' ⬝ᵥ β < 0 := by_contra fun z => by nlinarith [mul_nonneg p'.le (not_lt.1 z)]
    omega
  · exact Or.inr (by simpa only [f2, neg_smul, one_smul, sub_neg_eq_add] using a')
  refine Or.inl (qEqZero_8 σ ?_)
  simp only [dotProduct_add, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [f1] at e
  rw [f2] at e'
  linarith
theorem existsCardStrongInductionOn (e0 : 0 < ε) (hq : q ∈ addSubgroupInProof_2 H Λ) (a : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ ν| ≤ ε ∧ (ε ∣ H.wt i ⬝ᵥ ν → H.wt i ∈ Λ'))
    (b : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ μ| ≤ ε) (e : ν = μ + ε • q) : ∃ ω ∈ tailIdentity_2 H Λ', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ μ := by
  obtain ⟨s, h, rfl⟩ := hq
  induction hN : s.card using Nat.strong_induction_on generalizing s ν with
  | _ N ih =>
  subst hN
  rcases s.empty_or_exists_mem with rfl | ⟨β, z⟩
  · exact ⟨1, one_mem _, fun v => by simp [e]⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z
  obtain ⟨⟨i, j, m, c, k⟩, h⟩ := Multiset.forall_mem_cons.1 h
  by_cases f : ∃ β' ∈ s, H.wt i ⬝ᵥ β' < 0
  · obtain ⟨β', z', f⟩ := f
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z'
    obtain ⟨h', h⟩ := Multiset.forall_mem_cons.1 h
    rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc β] at e
    rcases restrictImpl_2 σ c k h' f with g | g
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a s h (by rwa [g, zero_add] at e) rfl
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a _ (Multiset.forall_mem_cons.2 ⟨g, h⟩)
        (by rwa [Multiset.sum_cons]) rfl
  have f1 : H.wt i ⬝ᵥ ν = ε := by
    have p : 0 ≤ H.wt i ⬝ᵥ s.sum := Multiset.sum_induction (fun y => 0 ≤ H.wt i ⬝ᵥ y) s
      (fun x y b c => dotProduct_add _ x y ▸ add_nonneg b c) (dotProduct_zero _).ge fun β' h => not_lt.1 fun z => f ⟨_, h, z⟩
    have := congrArg (H.wt i ⬝ᵥ ·) e
    simp only [Multiset.sum_cons, dotProduct_add, dotProduct_smul, c.two, smul_eq_mul] at this
    nlinarith [abs_le.1 (a i k).1, abs_le.1 (b i k), mul_nonneg e0.le p]
  have f2 : ∀ v, ChevalleyGroups.ratFuncEqTop (H.wt i) β v ⬝ᵥ ν = v ⬝ᵥ (ν - ε • β) := fun v => by
    rw [singleIdentity_24, f1, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
  obtain ⟨ω, p, r⟩ := ih _ (by simp) (ν := ν - ε • β) (fun d g => by
    obtain ⟨d', g'⟩ := σ.rangeMembership_9 c ⟨d, rfl⟩
    refine ⟨by rw [← f2, ← g']; exact (a d' (g' ▸ σ.addMemRangeMembershipMem (tailIdentityMembership c k) g)).1, fun z => (a d g).2 ?_⟩
    rw [dotProduct_sub, dotProduct_smul] at z
    exact (dvd_sub_left (dvd_mul_right _ _)).1 z) s h (by rw [e, Multiset.sum_cons]; module) rfl
  exact ⟨_, mul_mem (tailIdentityMembership c ((a i k).2 (f1 ▸ dvd_rfl))) p, fun v => (f2 _).trans (r v)⟩
theorem matrixGt_24 (e0 : 0 < ε) (ν) : ∃ η, ∀ i, |H.wt i ⬝ᵥ (ν - ε • η)| ≤ ε := by
  let f := fun η : Fin l → ℤ => (∑ a, (H.wt a ⬝ᵥ (ν - ε • η)) ^ 2).toNat
  have k : ∀ i, H.wt i ⬝ᵥ (ν - ε • Function.argmin f) ≤ ε := fun i => not_lt.1 fun z => by
    obtain ⟨j, m, β, c⟩ := σ.existsTop_2 (valueNeZero_39 (e0.trans z).ne')
    have a := Function.argmin_le f (Function.argmin f + β)
    have b := c.sumIdentity_21 (ν - ε • Function.argmin f)
    rw [Int.toNat_le, Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_add, ← sub_sub] at a
    generalize ν - ε • Function.argmin f = y at *
    have : ∑ a, (H.wt a ⬝ᵥ (y - ε • β)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ y) ^ 2 - ε * (2 * ∑ a, H.wt a ⬝ᵥ β * H.wt a ⬝ᵥ y) +
        ε ^ 2 * ∑ a, (H.wt a ⬝ᵥ β) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith [mul_pos (mul_pos e0 c.aIdentity) (sub_pos.2 z)]
  refine ⟨_, fun i => abs_le.2 ⟨?_, k i⟩⟩
  obtain ⟨j, e⟩ := topInProof σ i
  have := k j
  rw [eqNegOfAddEqZeroRightNegDotProductEq e] at this
  omega
omit σ

variable {R : Type} [CommRing R] {A : Subring R} {g g' : FlipCondition n R}
theorem existsExistsSubringTwo (γ : StdIsUnitSepData H A) {ω} (h : ω ∈ tailIdentity_2 H Λ) : ∃ s ∈ G H Λ A, ∃ w, ProjectiveVarietiesCondition H w s ∧ ∀ v, w v = ω v := by
  obtain ⟨s, a, w, b, c⟩ := γ.existsSubring h
  exact ⟨_, generalLinearGroupMembership γ.two a, w, fun i j f => congrArg Subtype.val (b i j f), LinearMap.congr_fun c⟩
theorem supLeMaxBoundMem {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A')
    (h : g ∈ G H Λ A) : g.map φ ∈ G H Λ A' :=
  (sup_le (maxBound fun ν u p q => show φ.mapMatrix _ ∈ G H Λ A' from mapMatrixEqUnits φ ν u ▸ Decompositions.gMembership (submonoidSubsetClosureMem ν (k _ p) (k _ q)))
    (monotoneLe fun i a b c d => show φ.mapMatrix _ ∈ G H Λ A' from mapMatrixIdentity_3 φ h2 i c ▸ Decompositions.leSupRightMvPolynomialMem a b (k _ d)) :
      T H A ⊔ U H A Λ ≤ (G H Λ A').comap (φ.mapMatrix : FlipCondition n R →+* FlipCondition n R')) h
theorem topMembership_2 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H A Ψ) : g.map φ ∈ U H ⊤ Ψ :=
  monotoneLe (M := (U H ⊤ Ψ).comap φ.mapMatrix) (fun i a b c _ => show φ.mapMatrix _ ∈ U H ⊤ Ψ from
    mapMatrixIdentity_3 φ h2 i c ▸ Decompositions.submonoidSubsetClosureMem_2 a b trivial) h
theorem fderivInProof [IsLocalRing A] (γ : StdIsUnitSepData H A) (δ : StdIsUnitSepKaData H A) (h : g ∈ G H Λ A) (k : ∀ a b, H.wt a ⬝ᵥ ν ≠ H.wt b ⬝ᵥ ν → g a b = 0) :
    g ∈ G H (evalGt Λ ν) A := by
  have γ' := (δ.map A.subtype).toTwoFamGenSymData
  have : Nontrivial R := A.subtype_injective.nontrivial
  obtain ⟨u, a, m, b, u', c, e⟩ := δ.evalIffAeval (fun _ _ => γ.xMemIntegralBound δ) (ν := ν) h fun a b f r _ => by
    rw [k a b (by rw [sub_dotProduct] at f; omega), zero_mul]
    exact zero_ne_one
  obtain ⟨w, d, e'⟩ := invInv γ' a
  have s : ∀ {M : FlipCondition n R}, M ∈ submoduleInProof_7 H R (evalGt Λ ν) → ∀ {y ρ}, y ∈ mvPolynomialInProof_6 H Λ A ρ → ρ = ν ∨ ρ = -ν →
      (y - 1) * M ∈ submoduleInProof_7 H R {v | v ⬝ᵥ ν ≠ 0} ∧ M * (y - 1) ∈ submoduleInProof_7 H R {v | v ⬝ᵥ ν ≠ 0} := fun p y ρ r t => by
    have := ((mvPolynomialIffSubmodule γ').1 (gMemMvPolynomial_2 r)).2
    have z : ∀ v ∈ mvPolynomialInProof_3 Λ ρ 0, v ⬝ᵥ ν ≠ 0 := fun v f z => by
      rcases t with rfl | rfl <;> simpa [z] using f.2
    exact ⟨mulMemSubmodule this p fun v f w f' => by simpa [add_dotProduct, (subalgebraIff.1 f').2] using z v f,
      mulMemSubmodule p this fun w f' v f => by simpa [add_dotProduct, (subalgebraIff.1 f').2] using z v f⟩
  have g0Impl : g ∈ submoduleInProof_7 H R (evalGt Λ ν) := fun i j f => by_contra fun z => f (subalgebraIff.2 ⟨by_contra fun y => z (gMemSubmodule h i j y), by
    rw [sub_dotProduct, sub_eq_zero]; exact by_contra fun y => z (k i j y)⟩)
  have := lBound (sub_mem g0Impl (gMemSubmodule b)) (show g - m ∈ submoduleInProof_7 H R {v | v ⬝ᵥ ν ≠ 0} from by
    convert sub_mem (s (gMemSubmodule b) c (.inl rfl)).2 (s g0Impl d (.inr rfl)).1 using 1
    rw [sub_mul, mul_sub, show w * g = m * u' by rw [e, mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e', one_mul]]
    noncomm_ring) fun v f z => z (subalgebraIff.1 f).2
  exact sub_eq_zero.1 this ▸ b
end PureShimura.ChevalleyGroups.TwoValMulTheory
