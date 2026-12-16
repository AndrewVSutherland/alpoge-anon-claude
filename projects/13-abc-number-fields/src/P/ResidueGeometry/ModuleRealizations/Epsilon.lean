import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace ArithmeticAllDegreesFormCondition_15
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem powDvdSub_2 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (x.val : WittVectorSubfieldCarrier p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p)) e.symm.dvd
  simpa using d

theorem zDivisibility (z : WittVectorSubfieldCarrier p) (h : z.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : WittVectorSubfieldCarrier p) ^ n * b, by ring⟩

theorem expBound_5 (x : WittVectorSubfieldCarrier p) (n : ℕ) : ∃ L : List (ℕ × PrimeFieldClosure p),
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - (L.map fun d =>
        (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := zDivisibility (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : WittVectorSubfieldCarrier p) ^ n * hy

theorem realZMODCondition_4 (v : IsUnitRealZMODConditionCarrier p) : v.RealZMODCondition (m + 1) v := fun l => by simp

theorem realZMODCondition {v v' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') : v'.RealZMODCondition (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem realZMODConditionV {v v' v'' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') (h' : v'.RealZMODCondition (m + 1) v'') :
    v.RealZMODCondition (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem realZMODCondition_6 {v v' w w' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') (h' : w.RealZMODCondition (m + 1) w') :
    (v + w).RealZMODCondition (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem realZMODCondition_3 (c : WittVectorSubfieldCarrier p) {v v' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') :
    (c • v).RealZMODCondition (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem mvPolynomialIdentity_54 (a : VectorModPow p m) (l : ℕ) : mvPolynomialInProof_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := rfl

theorem submoduleSubfieldEqZero : wittVectorTeichmuller ([] : List (VectorModPow p m × PrimeFieldClosure p)) = 0 := rfl

theorem wittVectorIdentity_50 (x : VectorModPow p m × PrimeFieldClosure p) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    wittVectorTeichmuller (x :: u) = WittVector.teichmuller p x.2 • mvPolynomialInProof_30 x.1 + wittVectorTeichmuller u := by
  simp [wittVectorTeichmuller]

theorem addIdentity_118 (u u' : List (VectorModPow p m × PrimeFieldClosure p)) : wittVectorTeichmuller (u ++ u') =
    wittVectorTeichmuller u + wittVectorTeichmuller u' := by
  simp [wittVectorTeichmuller]

def submoduleSubfieldSubfield_3 (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : List (VectorModPow p m × PrimeFieldClosure p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • basisVec l, d.2)

theorem finsuppSingle_11 (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum := by
  induction L with
  | nil => simp [submoduleSubfieldSubfield_3, submoduleSubfieldEqZero]
  | cons d L ih =>
    rw [submoduleSubfieldSubfield_3, List.map_cons, wittVectorIdentity_50, ← submoduleSubfieldSubfield_3, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [mvPolynomialInProof_30, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem memMapMem {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PrimeFieldClosure p)) : ∀ y ∈ submoduleSubfieldSubfield_3 (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem powDvdWittVector (L : List (ℕ × PrimeFieldClosure p)) : (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum -
      (L.map fun d => (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := powDvdSub_2 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittVectorSubfieldCarrier p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) -
        (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) - (p :
            WittVectorSubfieldCarrier p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem existsSubfield_3 (l : ℕ) (x : WittVectorSubfieldCarrier p) : ∃ L : List (ℕ × PrimeFieldClosure p),
    (wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) l L)).RealZMODCondition (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := expBound_5 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [finsuppSingle_11]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (powDvdWittVector (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem powIdentity_17 (w : IsUnitRealZMODConditionCarrier p) (hw : w 0 = 0) : ∃ u : List (VectorModPow p m × PrimeFieldClosure p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (wittVectorTeichmuller u).RealZMODCondition (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [submoduleSubfieldEqZero]; exact realZMODCondition_4 _⟩) ?_
  intro l x f hl hx ih hw
  have rEqZero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hAlgebraMapNeZero : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (rEqZero.resolve_right hAlgebraMapNeZero)
  obtain ⟨L, hL⟩ := existsSubfield_3 (m := m) l x
  refine ⟨submoduleSubfieldSubfield_3 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact memMapMem hAlgebraMapNeZero L y h
    · exact hu y h
  · rw [addIdentity_118]
    exact realZMODCondition_6 hL hc

theorem addIdentity_318 (g : stableGLModPow p m) (v v' : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (v + v') =
    sumMvPolynomial g v + sumMvPolynomial g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem finsuppSumSmulIndexEq (g : stableGLModPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (c • v) =
    c • sumMvPolynomial g v := by
  rw [sumMvPolynomial, Finsupp.sum_smul_index' fun k => zero_smul (WittVectorSubfieldCarrier p) (mvPolynomialInProof_30 (g.1 (basisVec k))), sumMvPolynomial,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem subIdentity_112 (g : stableGLModPow p m) (v v' : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (v - v') =
    sumMvPolynomial g v - sumMvPolynomial g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem sumIdentity_209 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (l : ℕ) :
    sumMvPolynomial g v l = v.sum fun k x => x * mvPolynomialInProof_30 (g.1 (basisVec k)) l := by
  rw [sumMvPolynomial, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem realZMODCondition_2 (g : stableGLModPow p m) {v v' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') :
    (sumMvPolynomial g v).RealZMODCondition (m + 1) (sumMvPolynomial g v') := fun l => by
  rw [← Finsupp.sub_apply, ← subIdentity_112, sumIdentity_209, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem mvPolynomialRealZMODCondition (g : stableGLModPow p m) (a : VectorModPow p m) :
    (sumMvPolynomial g (mvPolynomialInProof_30 a)).RealZMODCondition (m + 1) (mvPolynomialInProof_30 (g.1 a)) :=
  fun l => by
    have hs : (mvPolynomialInProof_30 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sumIdentity_209, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (mvPolynomialInProof_30 (g.1 (basisVec k)) l), mvPolynomialIdentity_54]
    simp only [mvPolynomialIdentity_54]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (basisVec k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := powDvdSub_2 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem realZMODConditionGt (g : stableGLModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    (sumMvPolynomial g (wittVectorTeichmuller u)).RealZMODCondition (m + 1) (wittVectorTeichmuller (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [submoduleSubfieldEqZero, List.map_nil, submoduleSubfieldEqZero, sumMvPolynomial, Finsupp.sum_zero_index]
    exact realZMODCondition_4 _
  | cons x u ih =>
    rw [wittVectorIdentity_50, addIdentity_318, finsuppSumSmulIndexEq, List.map_cons, wittVectorIdentity_50]
    exact realZMODCondition_6 (realZMODCondition_3 _ (mvPolynomialRealZMODCondition g x.1)) ih

omit [Fact p.Prime] in
theorem valueEqZero_152 {g : stableGLModPow p m} (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) {v : VectorModPow p m}
    (hvImpl : v 0 = 0) : g.1 v 0 = 0 :=
  subgroupZModIff.1 (hH.le (Submodule.mem_map_of_mem (subgroupZModIff.2 hvImpl)))

omit [Fact p.Prime] in
theorem withZeroMulIntIdentity {g : stableGLModPow p m} (hg : g.1 (basisVec 0) = basisVec 0) (v : VectorModPow p m) : g.1 v =
    v 0 • basisVec 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem submoduleIdentity_93 {g : stableGLModPow p m} (hg : g.1 (basisVec 0) = basisVec 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) (u : VectorModPow p m) :
    g * submoduleInProof_42 0 u = submoduleInProof_42 0 (g.1 u) * g := by
  have off : ∀ v : VectorModPow p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => valueEqZero_152 hH Finsupp.erase_same
  have zero : ∀ v : VectorModPow p m, g.1 v 0 = v 0 := fun v => by
    rw [withZeroMulIntIdentity hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [withZeroMulIntIdentity hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((submoduleInProof_42 0 u).1 v) = (submoduleInProof_42 0 (g.1 u)).1 (g.1 v)
  rw [submoduleEqErase, submoduleEqErase, map_add, map_smul, zero, erase]

section Action
variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {g : stableGLModPow p m}

theorem gamIdentity_23 (hg : g.1 (basisVec 0) = basisVec 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) (u : VectorModPow p m) (D : ℕ)
    (t : PrimeFieldClosure p) :
    X.a g * X.gam 0 u D t = X.gam 0 (g.1 u) D t * X.a g := by
  have fix : X.subfieldInProof_8 g (X.nlImpl 0) = X.nlImpl 0 := by
    rw [← X.mvPolynomialIdentity_33, X.subfieldEqMvPolynomial_2 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (PrimeFieldClosure p)ˣ, X.a g * subgroupSub ((X.nlImpl 0).tor p D s) =
      subgroupSub ((X.nlImpl 0).tor p D s) * X.a g :=
    fun s => by rw [X.torEqSubfield, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.gamEqOne, X.gamEqOne, mul_one, one_mul]
  · simp only [SubfieldActSubgroupZModModulesData.gam, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (submoduleInProof_42 0 u)), ← map_mul,
        submoduleIdentity_93 hg hH,
      map_mul, mul_assoc, comm]

theorem mulIdentity_372 (hg : g.1 (basisVec 0) = basisVec 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) (u : List (VectorModPow p m × PrimeFieldClosure p))
    (D : ℕ) :
    X.a g * X.subInProof_6 D u = X.subInProof_6 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [SubfieldActSubgroupZModModulesData.subInProof_6]
  | cons x u ih =>
    simp only [SubfieldActSubgroupZModModulesData.subInProof_6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamIdentity_23 X hg hH, mul_assoc, ih, mul_assoc]

theorem mulSmulMulIdentityGt (hg : g.1 (basisVec 0) = basisVec 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) (u : List (VectorModPow p m × PrimeFieldClosure p))
    (D : ℕ) :
    X.a g • X.finrankEqSubmodule D u = X.finrankEqSubmodule D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [SubfieldActSubgroupZModModulesData.finrankEqSubmodule, SubfieldActSubgroupZModModulesData.finrankEqSubmodule, ← mul_smul, mulIdentity_372 X hg hH, mul_smul,
      X.zModSubfieldEq g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [valuationStrictBound, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def submoduleSubfieldSubfield_5 (a : ℕ) (t : PrimeFieldClosure p) (u : List (VectorModPow p m × PrimeFieldClosure p)) : List (VectorModPow p m × PrimeFieldClosure p) :=
  u.flatMap fun x => [(x.1 - x.1 a • basisVec a, x.2), (x.1 a • basisVec a, t * x.2)]

theorem valueEqZero_391 {a : ℕ} (ha : a ≠ 0) (t : PrimeFieldClosure p) {u : List (VectorModPow p m × PrimeFieldClosure p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ submoduleSubfieldSubfield_5 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem wittVectorIdentity_65 (a : ℕ) (t : PrimeFieldClosure p) (u : List (VectorModPow p m × PrimeFieldClosure p)) (l : ℕ) :
    wittVectorTeichmuller (submoduleSubfieldSubfield_5 a t u) l = if l =
        a then WittVector.teichmuller p t * wittVectorTeichmuller u l else wittVectorTeichmuller u l := by
  induction u with
  | nil => simp [submoduleSubfieldSubfield_5, submoduleSubfieldEqZero]
  | cons x u ih =>
    rw [submoduleSubfieldSubfield_5, List.flatMap_cons, ← submoduleSubfieldSubfield_5, addIdentity_118, wittVectorIdentity_50, wittVectorIdentity_50,
        submoduleSubfieldEqZero,
      wittVectorIdentity_50]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mvPolynomialIdentity_54, ih, map_mul,
        add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem realZMODConditionUpdate {a : ℕ} (t : PrimeFieldClosure p) {u : List (VectorModPow p m × PrimeFieldClosure p)} {w : IsUnitRealZMODConditionCarrier p}
    (h : (wittVectorTeichmuller u).RealZMODCondition (m + 1) w) :
    (wittVectorTeichmuller (submoduleSubfieldSubfield_5 a t u)).RealZMODCondition (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [wittVectorIdentity_65, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def subfieldInProof_42 (u : List (VectorModPow p m × PrimeFieldClosure p)) : submoduleSubfieldSubfield_2 p m ℕ :=
  u.map fun x => (x.1, fun i => subfieldInProof_7 i x.2)

def subfieldInProof_74 (a : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) : monoidAlgebraColIdentity (ℕ → PrimeFieldClosure p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • colIdentity fun i => subfieldInProof_7 i x.2).sum

def submoduleSubfieldSubfield_4 (a : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) : toAffinePoint_9 p m ℕ :=
  finiteDimensionalAdjoin (u.map fun x => (x.1 - x.1 a • basisVec a, fun i => subfieldInProof_7 i x.2))

theorem castSmulEqZsmulZModEq (c : ZMod (p ^ (m + 1))) (v : VectorModPow p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem subfieldIdentity_16 (a : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    finiteDimensionalAdjoin (subfieldInProof_42 u) = smImpl (subfieldInProof_74 a u) (basisVec a) + submoduleSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldInProof_42, subfieldInProof_74, submoduleSubfieldSubfield_4, finiteDimensionalAdjoin, subringMvPowerSeries_3]
  | cons x u ih =>
    simp only [subfieldInProof_42, subfieldInProof_74, submoduleSubfieldSubfield_4, List.map_cons, List.sum_cons, finsuppIdentity_17] at ih ⊢
    rw [ih, addIdentity_37, colIdentityEqFinsupp, castSmulEqZsmulZModEq]
    have e : (Finsupp.single (fun i => subfieldInProof_7 i x.2) x.1 : toAffinePoint_9 p m ℕ) =
        Finsupp.single (fun i => subfieldInProof_7 i x.2) (x.1 a • basisVec a) +
          Finsupp.single (fun i => subfieldInProof_7 i x.2) (x.1 - x.1 a • basisVec a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem valueEqZero_393 (a : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) (s : ℕ → PrimeFieldClosure p) :
    submoduleSubfieldSubfield_4 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [submoduleSubfieldSubfield_4, finiteDimensionalAdjoin]
  | cons x u ih =>
    simp only [submoduleSubfieldSubfield_4, List.map_cons, finsuppIdentity_17] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem mulIdentity_428 (D : ℕ) (t s : PrimeFieldClosure p) : subfieldInProof_7 D (t * s) =
    subfieldInProof_7 D t * subfieldInProof_7 D s :=
  map_mul _ t s

theorem colIdentityIdentity_4 (r s : ℕ → PrimeFieldClosure p) (z : ℤ) : colIdentity r * (z • colIdentity s) = z • colIdentity (r * s) := by
  rw [mul_smul_comm, colIdentity, colIdentity, colIdentity, MonoidAlgebra.single_mul_single, one_mul]

theorem subfieldEqColIdentity (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    finiteDimensionalAdjoin (subfieldInProof_42 (submoduleSubfieldSubfield_5 a (t : PrimeFieldClosure p) u)) =
      smImpl ((colIdentity fun i => ((adjoinRoot i t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) * subfieldInProof_74 a u)
               (basisVec a) + submoduleSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldInProof_42, submoduleSubfieldSubfield_5, subfieldInProof_74, submoduleSubfieldSubfield_4, finiteDimensionalAdjoin, subringMvPowerSeries_3]
  | cons x u ih =>
    have e : (fun i => subfieldInProof_7 i ((t : PrimeFieldClosure p) * x.2)) =
        (fun i => ((adjoinRoot i t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) * fun i => subfieldInProof_7 i x.2 :=
      funext fun i => mulIdentity_428 i _ _
    simp only [subfieldInProof_42, submoduleSubfieldSubfield_5, subfieldInProof_74, submoduleSubfieldSubfield_4, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, addIdentity_112, finsuppIdentity_17] at ih ⊢
    rw [ih, mul_add, addIdentity_37, colIdentityIdentity_4, colIdentityEqFinsupp, castSmulEqZsmulZModEq, ← e, show finiteDimensionalAdjoin ([] : submoduleSubfieldSubfield_2 p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

def atomSup_2 (u : List (VectorModPow p m × PrimeFieldClosure p)) (D : ℕ) : Ω.F := X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)

def SubmoduleSubfieldSubfieldCondition_4 (w : IsUnitRealZMODConditionCarrier p) (y : Ω.F) : Prop :=
  ∃ u : List (VectorModPow p m × PrimeFieldClosure p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wittVectorTeichmuller u).RealZMODCondition (m + 1) w ∧ AtTopCondition_2 p (atomSup_2 X u) y

def epsilonInProof_2 (w : IsUnitRealZMODConditionCarrier p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (SubmoduleSubfieldSubfieldCondition_4 X w)

omit [Fact p.Prime] in
theorem hcAnd_2 {L : Type} [CompleteRankLattice L] {x x' : ℕ → L2Filtration L} {y : L2Filtration L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : AtTopCondition_2 p x' y) :
        AtTopCondition_2 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem atomSupEpsilon (lim : PrimeSubfieldCondition_2) (hcg : SubmoduleSubfieldSubfieldCondition_2 X) (hca : SubmoduleSubfieldSubfieldCondition_3 X)
    (u : List (VectorModPow p m × PrimeFieldClosure p)) (w : IsUnitRealZMODConditionCarrier p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (wittVectorTeichmuller u).RealZMODCondition (m + 1) w) :
    AtTopCondition_2 p (atomSup_2 X u) (epsilonInProof_2 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (atomSup_2 X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := SubmoduleSubfieldSubfieldCondition_4 X w) ⟨y, u, hu, hw, hy⟩
  exact hcAnd_2 (hcg u u' hu hu' (realZMODConditionV hw (realZMODCondition hw'))) hl

theorem epsilonIdentity (lim : PrimeSubfieldCondition_2) (hcg : SubmoduleSubfieldSubfieldCondition_2 X) (hca : SubmoduleSubfieldSubfieldCondition_3 X) (g : stableGLModPow p m)
    (w : IsUnitRealZMODConditionCarrier p)
    (hw : w 0 = 0) (hg : g.1 (basisVec 0) = basisVec 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) :
    X.a g • epsilonInProof_2 X w = epsilonInProof_2 X (sumMvPolynomial g w) := by
  obtain ⟨u, hu, hc⟩ := powIdentity_17 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact valueEqZero_152 hH (hu y hy)
  have existsMatrixFull : AtTopCondition_2 p (atomSup_2 X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • epsilonInProof_2 X w) := by
    obtain ⟨c, hc'⟩ := atomSupEpsilon X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : atomSup_2 X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • atomSup_2 X u D := by
      rw [atomSup_2, atomSup_2, mulSmulMulIdentityGt X hg hH]
      simp [submoduleSubfieldSubfield, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ existsMatrixFull (atomSupEpsilon X lim hcg hca _ _ hu'
    (realZMODConditionV (realZMODCondition (realZMODConditionGt g u)) (realZMODCondition_2 g hc)))

theorem existsAtTopTor {a : ℕ} (ha : a ≠ 0) (t : (PrimeFieldClosure p)ˣ) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • atomSup_2 X u D)
      (atomSup_2 X (submoduleSubfieldSubfield_5 a (t : PrimeFieldClosure p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.valuationBound_35 (subfieldInProof_42 u)).smul fun D i => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot i t))
  rw [subfieldIdentity_16 a u] at s₁
  have s₂ := X.torGt ha (subfieldInProof_74 a u) (valueEqZero_393 a u) fun i => adjoinRoot i t
  have s₃ := X.valuationBound_35 (subfieldInProof_42 (submoduleSubfieldSubfield_5 a (t : PrimeFieldClosure p) u))
  rw [subfieldEqColIdentity a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (VectorModPow p m × PrimeFieldClosure p), ∀ D, X.valuationBound_13 (subfieldInProof_42 v) D D = atomSup_2 X v D :=
      fun v D => by
    simp [SubfieldActSubgroupZModModulesData.valuationBound_13, submoduleSubfieldSubfield_2.at, subfieldInProof_42, atomSup_2, submoduleSubfieldSubfield, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem torGt_2 (lim : PrimeSubfieldCondition_2) (hcg : SubmoduleSubfieldSubfieldCondition_2 X) (hca : SubmoduleSubfieldSubfieldCondition_3 X) {a : ℕ}
    (t : (PrimeFieldClosure p)ˣ)
    (w : IsUnitRealZMODConditionCarrier p) (ha : a ≠ 0) (hw : w 0 = 0) :
    AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • epsilonInProof_2 X w)
      (epsilonInProof_2 X (w.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := powIdentity_17 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := atomSupEpsilon X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := existsAtTopTor X ha t u
  obtain ⟨c₃, h₃⟩ := atomSupEpsilon X lim hcg hca _ _ (valueEqZero_391 ha _ hu)
      (realZMODConditionUpdate (t : PrimeFieldClosure p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end ArithmeticAllDegreesFormCondition_15

open ArithmeticAllDegreesFormCondition_15 in
theorem limEpsilon : ArithmeticAllDegreesFormCondition_15 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := epsilonInProof_2 X
           word := fun u w hu hw => atomSupEpsilon X lim hcg hca u w hu hw
           move := fun g w hw hg hH => epsilonIdentity X lim hcg hca g w hw hg hH
           submoduleLeSum := fun a t w ha hw => torGt_2 X lim hcg hca t w ha hw }⟩

end Arithmetic.AllDegreesForm
