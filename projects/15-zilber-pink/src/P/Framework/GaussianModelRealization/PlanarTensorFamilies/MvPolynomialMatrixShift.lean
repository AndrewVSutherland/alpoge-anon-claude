module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SupIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem kroneckerMapTraceEnd.addIdentity_55 (a : kroneckerMapTraceEnd) (c : ℝ) (x) : (a.up c).supportLeUniv x = a.supportLeUniv x + c := by
  exact (add_assoc _ _ _).symm

theorem kroneckerMapTraceEnd.ZXCondition.up {a b : kroneckerMapTraceEnd} (h : a.ZXCondition b) (c : ℝ) : (a.up c).ZXCondition (b.up c) :=
  Relation.ReflTransGen.lift (fun a : kroneckerMapTraceEnd => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [kroneckerMapTraceEnd.addIdentity_55, kroneckerMapTraceEnd.addIdentity_55]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem kroneckerMapTraceEnd.zXConditionEq (G : ℝ) (a : kroneckerMapTraceEnd) (wt : ∀ v, a.X v → ℝ) (finsuppStrictBound : ℝ)
    (h : ∀ x, (a.leftInvSourceEq a.y wt finsuppStrictBound).supportLeUniv x = a.supportLeUniv x) : (a.leftInvSourceEq a.y wt finsuppStrictBound).ex F G = a.ex F G :=
  notNotIteTrueEq F G
    (ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [leftInvSourceEq])
      fun x _ => (h x).le)
    (ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [leftInvSourceEq])
      fun x _ => (h x).ge)

theorem kroneckerMapTraceEnd.shiftIdentity_6 (G : ℝ) (a : kroneckerMapTraceEnd) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [shiftEqZMod F a h]

theorem kroneckerMapTraceEnd.reflTransGenEq {F F' : Flat} (h : ExpMulCondition F F') (G : ℝ) (a : kroneckerMapTraceEnd) :
    a.ex F' G = a.matrixGeneralLinearGroup.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [zModIdentity_65 h a]

theorem kroneckerMapTraceEnd.valueEqZero_84 (G : ℝ) {a : kroneckerMapTraceEnd} (h : a.T = 0) : a.ex F G = 0 :=
  valueEqZero_147 F G h

def mvPolynomialMatrix.shift (e : mvPolynomialMatrix A) (p : EuclideanPlane) : mvPolynomialMatrix A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem mvPolynomialMatrix.Loc.shift {e e' : mvPolynomialMatrix A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, submonoidMembership_2 hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem inlIdentity_5 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (z) :
    (integralIdentityIdentity_2 s t u k).supportLeUniv z = t.supportLeUniv (fun l => z (.inl l)) + u.supportLeUniv fun l => z (.inr l) :=
  mvPolynomialMatrix.inlIdentity_4 t u z

private theorem shiftIdentity_18 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (z) :
    (integralIdentityIdentity_2 s t u k).T z =
      (((t.shift !₂[0, s]).mul u).natDegreeNeEval fun _ : Unit => Function.uncurry k).T () z := by
  simp only [integralIdentityIdentity_2, mvPolynomialMatrix.natDegreeNeEval, mvPolynomialMatrix.mul, mvPolynomialMatrix.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem shiftUncurry {s : ℝ} {t t' : mvPolynomialMatrix B} {u u' : mvPolynomialMatrix A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (integralIdentityIdentity_2 s t u k).MatrixTranslateIsSymmPhaseCases (integralIdentityIdentity_2 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').natDegreeNeEval fun _ : Unit => Function.uncurry k
  exact kroneckerMapTraceEnd.iffSubmonoid hK (fun x => by simp only [shiftIdentity_18]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [shiftIdentity_18] using h0)

theorem zXCondition_4 {s : ℝ} {t t' : mvPolynomialMatrix B} {u u' : mvPolynomialMatrix A} (h : t.ZXCondition t') (h' : u.ZXCondition u')
    (k : B → A → ℚ) : (integralIdentityIdentity_2 s t u k).ZXCondition (integralIdentityIdentity_2 s t' u' k) :=
  (Relation.ReflTransGen.lift (integralIdentityIdentity_2 s · u k)
    (fun _ _ hs => shiftUncurry (mvPolynomialMatrix.locIff.1 hs).2 (.reflImpl u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (integralIdentityIdentity_2 s t' · k)
    (fun _ _ hs => shiftUncurry (.reflImpl t') (mvPolynomialMatrix.locIff.1 hs).2 k) _ _ h')

theorem comapSubmoduleIdentity_10 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    integralIdentityIdentity_2 s (t.comapSubmodule φ) (u.comapSubmodule ψ) k' = integralIdentityIdentity_2 s t u k := by
  show (integralIdentityIdentity_2 s t u k).evalIffShift _ = (integralIdentityIdentity_2 s t u k).evalIffShift (integralIdentityIdentity_2 s t u k).T
  congr 1; funext z
  simpa only [integralIdentityIdentity_2, mvPolynomialMatrix.comapSubmodule, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aevalIdentityIdentity_82 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    integralIdentityIdentity_2 s t u k = integralIdentityIdentity_2 s t (u.natDegreeNeEval k) fun β β' => aevalIdentity_3 (β = β') := by
  show (integralIdentityIdentity_2 s t u k).evalIffShift (integralIdentityIdentity_2 s t u k).T = (integralIdentityIdentity_2 s t u k).evalIffShift _
  congr 1; funext z
  simp only [integralIdentityIdentity_2, mvPolynomialMatrix.natDegreeNeEval, mul_assoc, aevalIdentityIdentity_7]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem shiftUncurryLoc {s : ℝ} (t : mvPolynomialMatrix B) {u : mvPolynomialMatrix A} {u' : mvPolynomialMatrix A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.natDegreeNeEval k).Loc (u'.natDegreeNeEval k')) : (integralIdentityIdentity_2 s t u k).MatrixTranslateIsSymmPhaseCases (integralIdentityIdentity_2 s t u' k') := by
  rw [aevalIdentityIdentity_82 s t u k, aevalIdentityIdentity_82 s t u' k']; exact shiftUncurry (.reflImpl t) h _

theorem addIdentity_217 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (c c' : ℝ) :
    integralIdentityIdentity_2 s (t.up c) (u.up c') k = (integralIdentityIdentity_2 s t u k).up (c + c') := by
  simp only [integralIdentityIdentity_2, mvPolynomialMatrix.up, kroneckerMapTraceEnd.up]; congr 1; ring

theorem zXConditionGt (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (c : ℚ) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u fun β α => c * k β α).ZXCondition (integralIdentityIdentity_2 s t u k) :=
  kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct <| shiftUncurryLoc t <| mvPolynomialMatrix.Loc.locInProof_10 id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (submonoidMembership c) (fun _ _ => by simp only [mvPolynomialMatrix.natDegreeNeEval, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem shiftGt_5 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((integralIdentityIdentity_2 s t u k).shift p).ZXCondition ((integralIdentityIdentity_2 (-s) u t fun α β => k β α).shift q) := by
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [kroneckerMapTraceEnd.shift, kroneckerMapTraceEnd.leftInvSourceEq, integralIdentityIdentity_2, h', add_assoc]
    · simp [kroneckerMapTraceEnd.shift, kroneckerMapTraceEnd.leftInvSourceEq, integralIdentityIdentity_2, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [kroneckerMapTraceEnd.shift, kroneckerMapTraceEnd.leftInvSourceEq, integralIdentityIdentity_2, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (inlIdentity_5 (-s) u t (fun α β => k β α) _).symm)
    exact (inlIdentity_5 s t u k z).trans (add_comm _ _)

theorem addZeroFinCasesGt (G s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).ex F G = (integralIdentityIdentity_2 (-s) u t fun α β => k β α).ex F G := by
  have h₁ := shiftGt_5 s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := shiftGt_5 (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← kroneckerMapTraceEnd.shiftIdentity_6 F G (integralIdentityIdentity_2 s t u k) 0,
    ← kroneckerMapTraceEnd.shiftIdentity_6 F G (integralIdentityIdentity_2 (-s) u t fun α β => k β α) !₂[0, s]]
  exact kroneckerMapTraceEnd.notNotIteTrueEq F G h₁ h₂

theorem finCasesAddCommEq (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).matrixGeneralLinearGroup = integralIdentityIdentity_2 (-s) t.matrixGeneralLinearGroup u.matrixGeneralLinearGroup k := by
  simp only [kroneckerMapTraceEnd.matrixGeneralLinearGroup, kroneckerMapTraceEnd.leftInvSourceEq, integralIdentityIdentity_2, mvPolynomialMatrix.matrixGeneralLinearGroup]; congr 1; funext v
  rcases v with l | l <;> simp [recInProof_2]
  ext i; fin_cases i <;> simp [add_comm]

end ArithmeticProofFramework.FlatRealization
