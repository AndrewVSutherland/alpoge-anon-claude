import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] [LstSubgroupCondition K γ] [LstSubgroupCondition K δ] [LstSubgroupCondition K E] {T : intermediateFieldInProof K}

class submoduleInProof_4 {K : Type} [Field K] (T : intermediateFieldInProof K) (s : Sc) {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : logDet T s (fun _ (p : α × β) => p.2 = f p.1) j
class IsAlgebraicCoeffCondition {K : Type} [Field K] (T : intermediateFieldInProof K) (s : Sc) {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : submoduleInProof_4 T s f j
class MatrixPderivGtNotAndCases {K : Type} [Field K] (T : intermediateFieldInProof K) (s : Sc) {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : submoduleInProof_4 T s f j
theorem mulIdentity.submatrixIdentity (c : contDiffAtEqFderiv K (α × β) ≤ s.mvPolynomialInProof_3 i) : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem mulIdentity.r (c : contDiffAtEqFderiv K (α × β) ≤ s.mvPolynomialInProof_3 i) : mulIdentity s (contDiffAtEqFderiv K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance IsAlgebraicCoeffCondition.subringLinearMap {f : α → β} [h : submoduleInProof_4 T s f i] : IsAlgebraicCoeffCondition T s f i := ⟨h⟩
instance (priority := 20) IsAlgebraicCoeffCondition.productSubmodules [Fintype σ] {f : α → σ → β} [mulIdentity s (contDiffAtEqFderiv K (α × (σ → β))) i] [h : ∀ x, IsAlgebraicCoeffCondition T s (fun a => f a x) j] :
    IsAlgebraicCoeffCondition T s f (max i j + 1) :=
  ⟨⟨(logDet.hIntervalIntegrableGt (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.continuousAtGt fun _ _ => funext_iff⟩⟩
namespace submoduleInProof_4
variable {f : α → β}
theorem up (h : submoduleInProof_4 T s f i) (l : i ≤ j := by omega) : submoduleInProof_4 T s f j := ⟨h.g.up l⟩
theorem continuousAtGt {g : α → β} (h : submoduleInProof_4 T s f i) (e : ∀ a, g a = f a) : submoduleInProof_4 T s g i := funext e ▸ h
instance (priority := 2000) natDegreeEqEval [IntermediateFieldLeAntisymmIffClass T] [h : MvPolynomialCarrier_3 K s f i] [mulIdentity s (contDiffAtEqFderiv K β) j] : submoduleInProof_4 T s f (max i j + 4) :=
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨logDet.eq.up⟩
variable [FInProof T s]
theorem differentiableOnGtEval (h : submoduleInProof_4 T s f i) {S : T.W → α → β → Prop} (h' : logDet T s (fun w (p : α × β) => S w p.1 p.2) j) :
    logDet T s (fun w a => S w a (f a)) (max i j + 1) :=
  (logDet.ex (S := fun w a b => b = f a ∧ S w a b) (h := .depGt (h := h.g) (h' := h'))).continuousAtGt fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : submoduleInProof_4 T s g i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (j : ℕ) [h' : IsAlgebraicCoeffCondition T s f j] :
    submoduleInProof_4 T s (fun a => g (f a)) (max i j + 4) :=
  have := mulIdentity.submatrixIdentity h'.p.g.c; have := mulIdentity.submatrixIdentity h.g.c; have := mulIdentity.r h.g.c
  ⟨(differentiableOnGtEval (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [FInProof T s] in
theorem mk' {g : α → γ} (h : submoduleInProof_4 T s f i) (h' : submoduleInProof_4 T s g j) : submoduleInProof_4 T s (fun a => (f a, g a)) (max i j + 3) :=
  have := mulIdentity.submatrixIdentity h.g.c; have := mulIdentity.r h.g.c; have := mulIdentity.r h'.g.c
  ⟨(logDet.depGt (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.continuousAtGt fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : submoduleInProof_4 T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : IsAlgebraicCoeffCondition T s f j] [v : IsAlgebraicCoeffCondition T s f' k] : submoduleInProof_4 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) powEqHasAntidiagonal {g : β → γ → δ} {f' : α → γ} [h : MatrixPderivGtNotAndCases T s (fun p : β × γ => g p.1 p.2) i] [IsAlgebraicCoeffCondition T s f j] [IsAlgebraicCoeffCondition T s f' k] :
    submoduleInProof_4 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) detNeAlgebraMap {g : β → γ} [h : MatrixPderivGtNotAndCases T s g i] [IsAlgebraicCoeffCondition T s f j] : submoduleInProof_4 T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) mvPolynomialEqT {ι : Type} {g : β → ι → γ} {c : ι} [h : MatrixPderivGtNotAndCases T s (fun b => g b c) i] [IsAlgebraicCoeffCondition T s f j] :
    submoduleInProof_4 T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) eNNRealIdentity [Fintype σ] {f : α → σ → β} {x : σ} [h : MatrixPderivGtNotAndCases T s (fun b : σ → β => b x) i] [submoduleInProof_4 T s f j] :
    submoduleInProof_4 T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : MatrixPderivGtNotAndCases T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [submoduleInProof_4 T s f j] : submoduleInProof_4 T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end submoduleInProof_4
namespace logDet
variable [FInProof T s]
theorem prodGt {S : T.W → β → Prop} (h : logDet T s S i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (j : ℕ) [h' : IsAlgebraicCoeffCondition T s f j] :
    logDet T s (fun w a => S w (f a)) (max i j + 2) :=
  have : mulIdentity s (contDiffAtEqFderiv K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.differentiableOnGtEval (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem logDetGtMax {S : T.W → β → γ → Prop} (h : logDet T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : IsAlgebraicCoeffCondition T s f j] [v : IsAlgebraicCoeffCondition T s g k] : logDet T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.prodGt α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) matrixGt_16 {f g : α → β} [h : IsAlgebraicCoeffCondition T s f i] [h' : IsAlgebraicCoeffCondition T s g j] : logDet T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.differentiableOnGtEval (S := fun _ a b => b = g a) h'.p.g
end logDet
namespace MatrixPderivGtNotAndCases
variable [IntermediateFieldLeAntisymmIffClass T]
instance (priority := 100) natDegreeNeEval_2 {g : β → γ} [h : MvPolynomialCarrier_3 K s (fun p : β × Unit => g p.1) i] [mulIdentity s (contDiffAtEqFderiv K γ) j] : MatrixPderivGtNotAndCases T s g (max i j + 5) :=
  ⟨(submoduleInProof_4.natDegreeEqEval (h := ⟨h.p.comp β _ _ (h' := detNeAlgebraMap h.p.c)⟩)).up⟩
variable [Field E] [subringPadicAlgCl K E] [mulIdentity s (contDiffAtEqFderiv K E) i]
instance evalLePow : MatrixPderivGtNotAndCases T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : logDet T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.continuousAtGt fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance fderivIdentity : MatrixPderivGtNotAndCases T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : logDet T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.continuousAtGt fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance instInvMatrix [Fintype σ] [DecidableEq σ] [mulIdentity s (Fintype.card σ) k] : MatrixPderivGtNotAndCases T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : logDet T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.continuousAtGt fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end MatrixPderivGtNotAndCases
instance logDet.mvPolynomialIdentity [Field E] [subringPadicAlgCl K E] {f : α → E} [h : logDet T s (fun _ a => f a = 0) i] : logDet T s (fun _ a => IsUnit (f a)) i :=
  (logDet.negDotProduct (h := h)).continuousAtGt fun _ _ => isUnit_iff_ne_zero
instance CsImpl.aevalIdentity_86 [CommRing E] [subringPadicAlgCl K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, mulIdentity s (A x y).natAbs i] :
    CsImpl K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (CsImpl.int (c := A y.1 y.2.1)).al y.2.2⟩
instance CsImpl.totalDegreeEqAeval [Field E] [CharZero E] [subringPadicAlgCl K E] {q : ℚ} [h : CsImpl ℚ s q i] : CsImpl K s (q : E) (i + 1) := .subringLinearMap (algebraMapIff_2 (Rat.castHom E) (h.al ()))
instance CsImpl.instCast [Field E] [CharZero E] [subringPadicAlgCl K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [CsImpl ℚ s A i] :
    CsImpl K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (CsImpl.totalDegreeEqAeval (q := A y.1 y.2.1)).al y.2.2⟩

instance MatrixPderivGtNotAndCases.mulIdentityNatAbs : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.continuousAtGt fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance MatrixPderivGtNotAndCases.finrankEqProd : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (norm : ℝ → ℝ) 4 := MatrixPderivGtNotAndCases.mulIdentityNatAbs
instance MatrixPderivGtNotAndCases.notBallCountable : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.continuousAtGt fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance MatrixPderivGtNotAndCases.sqrtInProof_2 : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s Real.sqrt 4 :=
  ⟨⟨(inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.continuousAtGt fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance MatrixPderivGtNotAndCases.valuationBound : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.continuousAtGt fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance MatrixPderivGtNotAndCases.aevalEqZero : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.continuousAtGt fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [LstSubgroupCondition ℝ α] [LstSubgroupCondition ℝ β] [FInProof intermediateFieldInProof_9 s] {f g : α → ℝ}
instance (priority := 40) logDet.rBound_10 [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s g j] : logDet intermediateFieldInProof_9 s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (logDet.logDetGtMax (S := fun _ x y => x ≤ y) logDet.le α f g i j).up
instance (priority := 40) logDet.TendstoValGtCondition [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s g j] : logDet intermediateFieldInProof_9 s (fun _ a => f a < g a) (max i j + 5) :=
  (logDet.logDetGtMax (S := fun _ x y => x < y) logDet.valuationStrictBound_2 α f g i j).up
instance (priority := 40) logDet.hBij [Fintype σ] [mulIdentity s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] :
    logDet intermediateFieldInProof_9 s (fun _ a => (f a).PosDef) (max i k + 13) := ((logDet.pderivEqTotalDegree (f := fun a => a)).prodGt α f i).up
instance MatrixPderivGtNotAndCases.valuationIdentity_7 [Fintype σ] [SeminormedAddCommGroup β] [h : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (norm : β → ℝ) i] [mulIdentity s (Fintype.card σ) k] :
    MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := mulIdentity.submatrixIdentity h.p.g.c
  ⟨⟨(inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.continuousAtGt fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance MatrixPderivGtNotAndCases.instIntermediateFieldDist [SeminormedAddCommGroup β] [ProjectiveVarietiesCondition_3 ℝ β] [h : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (norm : β → ℝ) i] : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := mulIdentity.submatrixIdentity h.p.g.c
  ⟨(inferInstance : submoduleInProof_4 intermediateFieldInProof_9 s (fun p : β × β => ‖p.1 - p.2‖) _).up.continuousAtGt fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [LstSubgroupCondition ℂ α] [FInProof intermediateFieldInProof_21 s] {f g : α → ℂ} [IsAlgebraicCoeffCondition intermediateFieldInProof_21 s f i]
instance (priority := 40) logDet.subalgebraConditionGt_2 : logDet intermediateFieldInProof_21 s (fun O a => f a ∈ O.1) (i + 3) := ((logDet.zModIff (f := fun a => a)).prodGt α f i).up
instance (priority := 40) logDet.priorityLogDet_2 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((logDet.instLogDetIntermediateField (f := fun a => a)).prodGt α f i).up
instance (priority := 40) logDet.priorityLogDet : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((logDet.instLogDetIntermediateField_2 (f := fun a => a)).prodGt α f i).up
variable [IsAlgebraicCoeffCondition intermediateFieldInProof_21 s g j]
instance (priority := 40) logDet.priorityLogDet_3 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (logDet.logDetGtMax (T := intermediateFieldInProof_21) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) logDet.comapIffValuation_5 α f g i j).up
instance (priority := 40) logDet.priorityLogDet_4 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (logDet.logDetGtMax (T := intermediateFieldInProof_21) (S := fun O x y => O.1.valuation x < O.1.valuation y) logDet.comapIffValuation_9 α f g i j).up
end

theorem maxIffAdd {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem valuationSubringInProof.up' {f : α → β} (h : valuationSubringInProof K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, maxIffAdd, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : valuationSubringInProof K s f j := h.up l
theorem submoduleInProof_4.up' {f : α → β} (h : submoduleInProof_4 T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, maxIffAdd, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : submoduleInProof_4 T s f j := h.up l
theorem logDet.up' {S : T.W → α → Prop} (h : logDet T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, maxIffAdd, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : logDet T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [mulIdentity s n j] [FInProof intermediateFieldInProof_9 s] : submoduleInProof_4 intermediateFieldInProof_9 s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := submoduleInProof_4.up' inferInstance
example [mulIdentity s n 0] [FInProof intermediateFieldInProof_9 s] : elimCard (s.mvPolynomialInProof_3 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := mvPolynomialValuationSubring s 99
example [mulIdentity s n 0] [FInProof intermediateFieldInProof_21 s] : IntermediateFieldValuationSubring (s.mvPolynomialInProof_3 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := mvPolynomialInProof_181 s 99

end PureShimuraBounds.K
