import P.CurvesOverFunctionFields.SlopeInequality.FrameLinear
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem boxMembership {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem submoduleISupInduction {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem boxInclusion {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem sMemBox (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact boxMembership trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem sumsMembership {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ sumsImpl k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem addSubgroupClosureInduction {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ sumsImpl k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem sumsBound {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : sumsImpl k A A' ≤ sumsImpl k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem valueEqZero_341 (h : UnivSupCondition b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem singleSumEqSingleEq (h : UnivSupCondition b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem oneIdentity_23 (h : UnivSupCondition b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using singleSumEqSingleEq h 1 l

theorem sumBound_8 (h : UnivSupCondition b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem linearIndependentInProof_9 (h : UnivSupCondition b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := sumBound_8 h a l
  rw [ha, valueEqZero_341 h] at this
  simpa using this

end Linear

theorem mulBoundInProof_5 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  unfold logLeNatAbs
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem subEqCard_2 (x : ℝ≥0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  unfold logLeNatAbs
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem negLeNegLogLeLogLe {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs y ≤ logLeNatAbs x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem valueEqZero_15 : logLeNatAbs 1 = 0 := by simp [logLeNatAbs]

theorem valueNonneg_5 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ logLeNatAbs x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem idealIdentityEqPow (D : Derivation k F F) (i : ℕ) (u q : F) : idealIdentity D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [idealIdentity, Module.End.pow_apply]

theorem idealIdentityIdentity_9 (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : idealIdentity D i (f • s) = f * idealIdentity D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', idealIdentityEqPow, idealIdentityEqPow, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem valuationBoundIffEval {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ valuationBound_4 D i ↔ ∀ j < i, idealIdentity D j s = 0 := by
  simp [valuationBound_4, Submodule.mem_iInf]

theorem placeAeval (D : Derivation k F F) : valuationBound_4 D 0 = ⊤ := by
  ext s
  simp [valuationBoundIffEval]

theorem valuationBoundIdentity_14 (D : Derivation k F F) (i : ℕ) : valuationBound_4 D (i + 1) = valuationBound_4 D i ⊓ LinearMap.ker (idealIdentity D i) := by
  ext s
  simp only [valuationBoundIffEval, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem valuationBoundBound_5 (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : valuationBound_4 D j ≤ valuationBound_4 D i :=
  fun _ hs => valuationBoundIffEval.2 fun m hm => valuationBoundIffEval.1 hs m (hm.trans_le h)

theorem valuationBoundMembership {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ valuationBound_4 D i) : f • s ∈ valuationBound_4 D i :=
  valuationBoundIffEval.2 fun j hj => by rw [idealIdentityIdentity_9, valuationBoundIffEval.1 hs j hj, mul_zero]

theorem mulIdentity_1315 (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem mulMemBox {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine submoduleISupInduction (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact boxMembership (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem boxMembership_2 {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [mulIdentity_1315]
  exact mulMemBox h (fun f hf => by simpa using hf) hs

theorem mulMemSums {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ sumsImpl k A A') : u ⊗ₜ[k] u' * s ∈ sumsImpl k B B' := by
  refine addSubgroupClosureInduction (p := fun s => u ⊗ₜ[k] u' * s ∈ sumsImpl k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact sumsMembership (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem mLeAdd (E E' : EqnLocallyOpensToBaseData k F) : (E + E').asIdealEqP = E.asIdealEqP + E'.asIdealEqP :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem finsuppEqMul (P : PlaceImpl k F) (n : ℤ) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def addMonoidHomMk_8 : EqnLocallyOpensToBaseData k F →+ ℤ := AddMonoidHom.mk' EqnLocallyOpensToBaseData.asIdealEqP mLeAdd

theorem depEqZero_3 : EqnLocallyOpensToBaseData.asIdealEqP (0 : EqnLocallyOpensToBaseData k F) = 0 := map_zero (addMonoidHomMk_8 (k := k) (F := F))

theorem mapNegEq (E : EqnLocallyOpensToBaseData k F) : (-E).asIdealEqP = -E.asIdealEqP := map_neg addMonoidHomMk_8 E

theorem aevalLeTotalDegree (E E' : EqnLocallyOpensToBaseData k F) : (E - E').asIdealEqP = E.asIdealEqP - E'.asIdealEqP := map_sub addMonoidHomMk_8 E E'

theorem mulIdentity_59 (n : ℤ) (E : EqnLocallyOpensToBaseData k F) : (n • E).asIdealEqP = n * E.asIdealEqP := map_zsmul addMonoidHomMk_8 n E

theorem pEqQ_2 {P P' : PlaceImpl k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem derivationRestrictScalars (D : Derivation k F F) : RedAlgebraMapMapAlgebraMapOnFunData (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace FrameDerivationCondition_2
variable {X : Frame k F} (Q : FrameDerivationCondition_2 X)

theorem algebraMapIdentity_38 (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem algebraMapIdentity_81 (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [mulIdentity_1315, map_mul, algebraMapIdentity_38, map_one, mul_one, Algebra.smul_def]

end FrameDerivationCondition_2

end Arithmetic.FunctionFieldCurves.SlopeInequality
