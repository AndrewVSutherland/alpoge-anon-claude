module
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.PrimeDigitModel
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension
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
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - (L.map fun d => (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := zDivisibility (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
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

theorem realZMODCondition_3 (c : WittVectorSubfieldCarrier p) {v v' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') : (c • v).RealZMODCondition (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem mvPolynomialIdentity_54 (a : VectorModPow p m) (l : ℕ) : mvPolynomialInProof_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := rfl

theorem submoduleSubfieldEqZero : wittVectorTeichmuller ([] : List (VectorModPow p m × PrimeFieldClosure p)) = 0 := rfl

theorem wittVectorIdentity_50 (x : VectorModPow p m × PrimeFieldClosure p) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    wittVectorTeichmuller (x :: u) = WittVector.teichmuller p x.2 • mvPolynomialInProof_30 x.1 + wittVectorTeichmuller u := by
  simp [wittVectorTeichmuller]

theorem addIdentity_118 (u u' : List (VectorModPow p m × PrimeFieldClosure p)) : wittVectorTeichmuller (u ++ u') = wittVectorTeichmuller u + wittVectorTeichmuller u' := by
  simp [wittVectorTeichmuller]


def submoduleSubfieldSubfield_3 (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : List (VectorModPow p m × PrimeFieldClosure p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • basisVec l, d.2)

theorem finsuppSingle_11 (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum := by
  induction L with
  | nil => simp [submoduleSubfieldSubfield_3, submoduleSubfieldEqZero]
  | cons d L ih =>
    rw [submoduleSubfieldSubfield_3, List.map_cons, wittVectorIdentity_50, ← submoduleSubfieldSubfield_3, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [mvPolynomialInProof_30, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem memMapMem {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PrimeFieldClosure p)) : ∀ y ∈ submoduleSubfieldSubfield_3 (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem powDvdWittVector (L : List (ℕ × PrimeFieldClosure p)) : (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum -
      (L.map fun d => (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := powDvdSub_2 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittVectorSubfieldCarrier p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) -
        (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) - (p : WittVectorSubfieldCarrier p) ^ d.1) := by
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

theorem powIdentity_17 (w : IsUnitRealZMODConditionCarrier p) (hw : w 0 = 0) : ∃ u : List (VectorModPow p m × PrimeFieldClosure p), (∀ y ∈ u, y.1 0 = 0) ∧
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

theorem addIdentity_318 (g : stableGLModPow p m) (v v' : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (v + v') = sumMvPolynomial g v + sumMvPolynomial g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem finsuppSumSmulIndexEq (g : stableGLModPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (c • v) = c • sumMvPolynomial g v := by
  rw [sumMvPolynomial, Finsupp.sum_smul_index' fun k => zero_smul (WittVectorSubfieldCarrier p) (mvPolynomialInProof_30 (g.1 (basisVec k))), sumMvPolynomial, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem subIdentity_112 (g : stableGLModPow p m) (v v' : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (v - v') = sumMvPolynomial g v - sumMvPolynomial g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem sumIdentity_209 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (l : ℕ) :
    sumMvPolynomial g v l = v.sum fun k x => x * mvPolynomialInProof_30 (g.1 (basisVec k)) l := by
  rw [sumMvPolynomial, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem realZMODCondition_2 (g : stableGLModPow p m) {v v' : IsUnitRealZMODConditionCarrier p} (h : v.RealZMODCondition (m + 1) v') :
    (sumMvPolynomial g v).RealZMODCondition (m + 1) (sumMvPolynomial g v') := fun l => by
  rw [← Finsupp.sub_apply, ← subIdentity_112, sumIdentity_209, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem mvPolynomialRealZMODCondition (g : stableGLModPow p m) (a : VectorModPow p m) : (sumMvPolynomial g (mvPolynomialInProof_30 a)).RealZMODCondition (m + 1) (mvPolynomialInProof_30 (g.1 a)) :=
  fun l => by
    have hs : (mvPolynomialInProof_30 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sumIdentity_209, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (mvPolynomialInProof_30 (g.1 (basisVec k)) l), mvPolynomialIdentity_54]
    simp only [mvPolynomialIdentity_54]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (basisVec k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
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

end ArithmeticAllDegreesFormCondition_15
end ArtinLSeries.WittLinearExtension
