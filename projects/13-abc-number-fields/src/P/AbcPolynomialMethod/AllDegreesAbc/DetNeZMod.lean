import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.WeightInr
import P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple ConstantTuple.ContainsSpecialLinearNumberField

namespace OneMonomialZeroTheory
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mulEqEval {L : Type} (v : elimInr fun _ : L => m + 1) : natDegreeBound p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natDegreeBound]
  field_simp
  ring

theorem inlInrEqDep_2 (a : ProjectiveVarietiesCondition fun _ : ArithmeticCarrier ι φ s => m + 1) :
    asIdealEqP p (inlInr_3 (m + 1) k τ) a * (p : ℝ) ^ m = depInProof_3 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP, depInProof_3]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, depInProof_3, depInProof_3, depInProof_3, map_add, Nat.cast_add]
  | single v c =>
    have e : inlInr_3 (m + 1) k τ v.1.1 = inlInr_14 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [inlInr_3, inlInr_14]
    rw [SigDepTheory.finsuppEqMul, depInProof_3, Finsupp.weight_single, mul_assoc, mul_assoc, mulEqEval, e,
        smul_eq_mul]
    push_cast
    rfl

theorem addIffInlInr {N : ℕ} {F : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1} :
    F ∈ submoduleInProof_141 p K (m + 1) k τ N ↔ F ∈ submoduleDep p _ K (inlInr_3 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show depInProof_3 p (m + 1) k τ a ≤ N ↔ asIdealEqP p _ a ≤ _
  rw [le_div_iff₀ hp, inlInrEqDep_2, Nat.cast_le]

theorem succPosMemAdd {N : ℕ} {T : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1} (h : T ∈ submoduleInProof_111 p K (m + 1) k τ N) :
    pNeTotalDegree K (m + 1) m.succ_pos T ∈ submoduleInProof_141 p K (m + 1) k τ N := by
  classical
  have key := (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ArithmeticCarrier ι φ s => m + 1) =>
      ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvPolynomialEqAlgebraMap_2 (WittVectorDegrees.mvPolynomialMembership _)
    (fun v => ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [pNeTotalDegree, aeval_X]
      split_ifs
      · exact WittVectorDegrees.monotoneMvPolynomial _ (Int.natCast_nonneg _) (WittVectorDegrees.MulCompatibleAddSubgroups.one _)
      · exact WittVectorDegrees.mvPolynomialMembership_2 _ v)
    fun a ha => by rw [WittVectorDegrees.finsuppIdentity_2]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) T = pNeTotalDegree K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittVectorDegrees.mvPolynomialIffSupport.1 (e ▸ key) a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def detNeZMod (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem aevalIdentityMemMul {x : ℝ} {B : idealMvPowerSeries K fun _ : κ => m + 1} (h : B ∈ submoduleDep_3 p _ K 1 1 ⊓ submoduleDep p _ K 1 x) :
    ev K _ (fun i => aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      submoduleDep_3 p _ K (valuationLtOne_2 (detNeZMod κ)) 1 ⊓ submoduleDep p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_, SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittVectorDegrees.AnalyticAtCondition (depInProof_10 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (detNeZMod κ)
        (0 : Pt p _ K))
        (if y ∈ detNeZMod κ then -1 else 0) m (aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := depMembership_9 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (detNeZMod κ)
          (0 : Pt p _ K) y
        (Nat.lt_succ_self m)
      simpa [Pt.map] using this
    have h1 := SigDepTheory.depMemSubmoduleDep_5 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).of_eqImpl (by simp [detNeZMod])) a
    rw [depEqAlgHom, AlgHom.id_apply] at h1
    exact depIffSupport_3.2 fun b hb => (depIffSupport_3.1 h.1 a ha).trans (depIffSupport_3.1 h1 b hb)
  · exact ((depMembership_3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (depMembership_3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).of_eqImpl
          (by simp)

theorem aevalAevalEqEvalEval {b : Pt p κ (idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1)}
    {r : Pt p (ArithmeticCarrier_3 κ φ s) (idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ submoduleInProof_141 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = aevalIff_5 ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submoduleInProof_111 p K (m + 1) k τ (e i * p ^ j))
    (a : ProjectiveVarietiesCondition fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1) (a' : ProjectiveVarietiesCondition fun _ : ArithmeticCarrier_3 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (pNeTotalDegree K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        pNeTotalDegree K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submoduleInProof_111 p K (m + 1) k τ N ∧ asIdealEqP p 1 a' = asIdealEqP p (valuationLtOne_2 (detNeZMod κ)) a ∧
      (N : ℝ) ≤ c * asIdealEqP p 1 a * (p : ℝ) ^ m ∧
      β ∈ submoduleDep p _ K (inlInr_3 (m + 1) k τ) (m * asIdealEqP p 1 a) ∧ β ∈ submoduleDep p _ K 1 (m * asIdealEqP p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ArithmeticCarrier ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1) ∈ submoduleDep p _ K ω x :=
    fun ω x hx => depBound_3 hx (by simpa using powMemDep (Q := 0) (γ := x) (p := p) (ω := ω)
                                       (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : ArithmeticCarrier_3 κ φ s => m + 1) r (monomial 0 1) ∈ submoduleInProof_111 p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : ProjectiveVarietiesCondition fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [asIdealEqP], by simp [asIdealEqP], one _ (by simp [asIdealEqP]),
              one _ (by simp [asIdealEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3Impl, f4, f5, pairIdentity_2⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvImpl, rfl⟩ := supportEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvImpl))
    · rw [mLeAdd, mLeAdd, e3Impl, f3Impl]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulMemDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulMemDep e6 pairIdentity_2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := mulEqEval (p := p) v
    have h0 := (valuePos_16 (p := p) v).le
    simp only [SigDepTheory.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : idealMvPowerSeries K fun _ : κ ⊕ κ => m + 1) = X v from rfl, depEqCoeff]
    generalize hvImpl : natDegreeBound p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffInlInr.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [asIdealEqP, valuationLtOne_2, detNeZMod],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupport.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupport.1 h1 z hz)⟩
      simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : elimInr fun _ : ArithmeticCarrier_3 κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar : ev K (fun _ : ArithmeticCarrier_3 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : idealMvPowerSeries K fun _ : ArithmeticCarrier_3 κ φ s => m + 1) = X w from rfl,
            depEqCoeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDepTheory.finsuppEqMul, ← hvImpl]
        simp [valuationLtOne_2, detNeZMod, natDegreeBound, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end OneMonomialZeroTheory
open OneMonomialZeroTheory

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial WittVectorDegrees

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def depAevalIff (N : ℤ) : Set (ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :=
  {a | (depInProof_3 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = aevalIff_5 ∧ 0 < v.1.2}

def restrictSupportToAddSubgroup : MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) where
  F N := (restrictSupport K (depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [depInProof_3], fun v hvImpl => absurd rfl hvImpl⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := supportEqAdd hc
    obtain ⟨hd1Impl, hd2Impl⟩ := ha hd
    obtain ⟨he1, he2Impl⟩ := hb he
    refine ⟨?_, fun v hvImpl => ?_⟩
    · have : depInProof_3 p n k τ (d + e) = depInProof_3 p n k τ d + depInProof_3 p n k τ e := by
        unfold depInProof_3; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hd1Impl he1
    · rw [Finsupp.add_apply] at hvImpl
      by_cases h : d v = 0
      · exact he2Impl v (by rw [h, zero_add] at hvImpl; exact hvImpl)
      · exact hd2Impl v h

variable {p K n k τ}

theorem supportIff_6 {N : ℤ} {x : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} :
    x ∈ (restrictSupportToAddSubgroup p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem monotoneInProof_49 : Monotone (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supportIff_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem wittVectorMapIntCast (m : ℕ) (c : ℤ) :
    AnalyticAtCondition (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))) := by
  have e : (c : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))) = coeffEqSupport p ℤ _ (c : WittVector p ℤ) := by
    rw [WittVectorDegrees.coeffEqSupport, map_intCast]
  classical
  rw [e]
  refine AnalyticAtCondition.coeffEqSupport (fun d => ?_) _
  rw [supportIff_6]
  intro a ha
  have hC : algebraMap ℤ (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [depInProof_3], fun v hvImpl => absurd rfl hvImpl⟩

theorem wittVectorWittVector_3 (m : ℕ) : AnalyticAtCondition (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (wittVector_26 p K n) := by
  classical
  intro j _
  rw [wittVector_26, WittVector.coeff_mk]
  split_ifs with h
  · rw [supportIff_6]
    intro a ha
    have ha' : Finsupp.single (⟨(aevalIff_5, j), h.2⟩ : elimInr (fun _ : ArithmeticCarrier ι φ s => n)) 1 = a := by
      by_contra hNeInProof
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg hNeInProof])
    subst ha'
    refine ⟨?_, fun v hvImpl => ?_⟩
    · unfold depInProof_3
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [inlInr_14, aevalIff_5]
    · erw [Finsupp.single_apply] at hvImpl
      split_ifs at hvImpl with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hvImpl
  · exact zero_mem _

theorem wittVectorUnfold_2 (m kkImpl : ℕ) :
    AnalyticAtCondition (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittVector_5 p K n kkImpl) := by
  unfold wittVector_5
  refine AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hpowImpl := ((wittVectorWittVector_3 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    monotoneInProof_49 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((wittVectorMapIntCast m _).mul hpowImpl).of_eqImpl (zero_add _)

end

theorem leRflSupportIff : PrimeWittVectorCondition_5 := by
  intro ι φ _ _ n s k τ p _ K _ kkImpl j hj
  have h := wittVectorUnfold_2 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j kkImpl j le_rfl
  rw [supportIff_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold submoduleInProof_141
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show depInProof_3 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end Arithmetic.E.ConstantHAbcStatementCondition

end

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def arithmeticInProof_79 (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem isWeightedHomogeneous_11 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem isWeightedHomogeneousMemRange {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomogeneous_11 p w (f i) e i n hi' (hf i hi')

theorem isWeightedHomogeneousEqPow (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticInProof_79 p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := isWeightedHomogeneousMemRange p (arithmeticInProof_79 p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (arithmeticInProof_79 p b) (c, i) using 1
      simp only [arithmeticInProof_79]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem isWeightedHomogeneousWittVector (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticInProof_79 p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hprop : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hprop
  have hA := isWeightedHomogeneousEqPow p b 0 n
  have hB := isWeightedHomogeneousEqPow p b 1 n
  have hAB : IsWeightedHomogeneous (arithmeticInProof_79 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (arithmeticInProof_79 p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomogeneous_11 p (arithmeticInProof_79 p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (arithmeticInProof_79 p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← hprop]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem hsuppWittVector_2 : PrimeWittVectorCondition_7 := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have hvImpl : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j hvImpl
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := isWeightedHomogeneousWittVector p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • arithmeticInProof_79 p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [arithmeticInProof_79, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end Arithmetic.E.ConstantHAbcStatementCondition

end
