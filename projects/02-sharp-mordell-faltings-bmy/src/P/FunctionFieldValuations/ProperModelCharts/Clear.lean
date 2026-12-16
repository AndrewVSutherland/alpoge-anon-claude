import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData
import P.FunctionFieldValuations.ProperModelCharts.RedIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open Polynomial CategoryTheory AlgebraicGeometry SmoothCurve
open scoped Classical Polynomial.Bivariate

namespace ExistsOfIsUnitSumAsSumRangeCMulTheory

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem mulNeZeroMulMem (h : SubringCondition_4 C x) (h' : SubringCondition_4 C x') : SubringCondition_4 C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem xDistinct (h : SubringCondition_4 C x) : SubringCondition_4 C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem univInProof_5 (h : SubringCondition_4 C x) (n : ℕ) : SubringCondition_4 C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem divMulDivCancel (h : SubringCondition_4 C x) (le : C ≤ C') : SubringCondition_4 C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem subgroupSubIffMul (h : SubringCondition_4 C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : SubringCondition_4 C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : IrredInlCondition F) {y : M.X} {f : M.X.functionField}

theorem ringHomIffBind : f ∈ localRing y ↔ M.ι f ∈ M.idealMvPowerSeries y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem valuationIffCoeff : IsUnitAt y f ↔ SubringCondition_4 (M.idealMvPowerSeries y) (M.ι f) := by
  rw [IsUnitAt, SubringCondition_4, ringHomIffBind M, ringHomIffBind M, map_inv₀, _root_.map_ne_zero]

theorem specMapIdentity_3 {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.idealMvPowerSeries y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, SubringCondition_4 (M.idealMvPowerSeries y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := NodalFamilyLemmas.integralInProof_3.injectiveAlgebraMap y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (valuationIffCoeff M).1 ((NodalFamilyLemmas.integralInProof_3.algebraMapIffIsUnit_2 _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → AlgebraicFunctionFields.V.valuationSubringInProof K L} {d : Derivation K L L}
  {k : ℕ} {A : GenIndexLocRedData Q d k}

theorem aevalAevalMemGen (c : EtaleCoordinates K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [EtaleCoordinates.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem presheafMemLocalRing (Δ : BaseRedAlgebraMapOnFunData K L m) {R : Subring K} {x : L} (h : OfEquivEquivCondition R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebraMapMemGen (ha i)) (genMembership ⟨i, rfl⟩)

theorem clear (Δ : BaseRedAlgebraMapOnFunData K L m) {R : Subring K} {b : Bool} (h : OfEquivEquivCondition R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := presheafMemLocalRing Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact algebraMapMemGen ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact genMembership ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : SpaceImpl A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.OriginValueCondition l g fun c => c.valuationBound_8 Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem submoduleIffDerivation {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (natDegreeLtDerivative A.ρ j) b ≤ S.X.idealMvPowerSeries y :=
  ((S.chartImpl j hj).2.1 b).2.2.2 y

include hj in
theorem existsAddSubgroup_4 {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.chartImpl j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem adjoinEqTop_2 {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    SubringCondition_4 (S.X.idealMvPowerSeries y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (submoduleIffDerivation S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have hvImpl : ∀ c ∈ (A.Δ j).valuationConditionIff b, c.φ ∈ S.X.idealMvPowerSeries y ∧ c.z ∈ S.X.idealMvPowerSeries y ∧ c.val c.h ∈ S.X.idealMvPowerSeries y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.chartImpl b c hc
    have hφ : c.φ ∈ S.X.idealMvPowerSeries y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, aevalAevalMemGen c _ (fun i i' => le (algebraMapMemGen (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := specMapIdentity_3 S.X _ _ (fun c hc => mul_mem (le (hβ c)) (hvImpl c hc).2.2) e
  have u' := subgroupSubIffMul u (le (hβ c)) (hvImpl c hc).2.2
  have lc : c.ring (natDegreeLtDerivative A.ρ j) ≤ S.X.idealMvPowerSeries y := genBound.2 ⟨fun a ha => le (algebraMapMemGen ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(hvImpl c hc).1, (hvImpl c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have primrecGtUnpair := divMulDivCancel (G.chartImpl b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have n2Impl := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, n2Impl.1, n2Impl.2, (div_ne_zero_iff.1 primrecGtUnpair.1).1⟩
  convert mulNeZeroMulMem primrecGtUnpair (xDistinct (univInProof_5 u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem existsRangeAdjoinLe (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := adjoinEqTop_2 S hg hj ((S.chartImpl j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem reduceInProof (hk : 0 < k) : IsAmple S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := existsAddSubgroup_4 S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.chartImpl j hj).2.1 b
  obtain ⟨a, subInProof_48, maxMatrix⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := existsRangeAdjoinLe S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (natDegreeLtDerivative A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' specialisesLeLogHeight (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, SubringCondition_4 (S.X.idealMvPowerSeries z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← valuationIffCoeff, Scheme.mem_basicOpen _ a z hz, ← NodalFamilyLemmas.integralInProof_3.algebraMapIffIsUnit_2,
      NodalFamilyLemmas.integralInProof_3.algebraMapEqPresheaf hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (adjoinEqTop_2 S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [valuationIffCoeff, e]
    exact mulNeZeroMulMem (univInProof_5 (adjoinEqTop_2 S hg hj hy).1 _) ((key y hy).2 maxMatrix)
  obtain ⟨b', hz⟩ := existsAddSubgroup_4 S hj hz
  obtain ⟨u, -, -, n⟩ := adjoinEqTop_2 S hg hj hz
  have le := (submoduleIffDerivation S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have prodEqMul := le (presheafMemLocalRing _ hu b')
  rw [ringHomIffBind, valuationIffCoeff, e]
  refine ⟨e' ▸ mul_mem m1 prodEqMul, fun hs => ?_⟩
  have unitsEqMul := subgroupSubIffMul (e' ▸ hs) m1 prodEqMul
  have subringInProof_19 : z ∈ S.U j b := (submoduleIffDerivation S hj).2 (genBound.2 ⟨fun a ha => le (algebraMapMemGen ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (genMembership ⟨i, rfl⟩)) unitsEqMul.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact subInProof_48 ((key z subringInProof_19).1 (subgroupSubIffMul hs (pow_mem (adjoinEqTop_2 S hg hj subringInProof_19).1.2.1 _) ((submoduleIffDerivation S hj).1 subringInProof_19 hβ)))

theorem mvPolynomialIntegralClosure : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), IsPresentation g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => existsRangeAdjoinLe S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (submoduleIffDerivation S h₀).1 ((S.chartImpl j₀ h₀).2.1 false).2.1 (algebraMapMemGen (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := existsAddSubgroup_4 S hj hV
  obtain ⟨u, n1, n2Impl, toNNRealSubmodule⟩ := adjoinEqTop_2 S hg hj hy
  have le := (submoduleIffDerivation S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [ringHomIffBind, e1]
    exact le (presheafMemLocalRing _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [valuationIffCoeff, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self toNNRealSubmodule]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [ringHomIffBind, e2]
    exact mul_mem u.2.2 (le (algebraMapMemGen (A.glue j hj _ (τ i).1.2).1))
  · rw [valuationIffCoeff, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact xDistinct u

end ExistsOfIsUnitSumAsSumRangeCMulTheory

theorem reduceInProof_3 (_h : ProjectiveDataProjectiveData_2) : ValuationBoundCondition_3 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨ExistsOfIsUnitSumAsSumRangeCMulTheory.reduceInProof S hg hk, ExistsOfIsUnitSumAsSumRangeCMulTheory.mvPolynomialIntegralClosure S hg⟩

end Arithmetic.FunctionFieldValuations
