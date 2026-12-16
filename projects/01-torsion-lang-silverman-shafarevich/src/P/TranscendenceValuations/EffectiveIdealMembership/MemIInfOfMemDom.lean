import P.ShafarevichVarieties.EffectiveDefinability.SubmoduleSubmodule
import P.ShafarevichVarieties.EffectiveDefinability.Nonnegative2
import P.TranscendenceValuations.EffectiveIdealMembership.LiminfIsProbabilityMeasure

set_option autoImplicit false
noncomputable section
namespace SubsemiringDepSubringCondition.IrreducibleOrFactorSubsetSdiffTheory
open MvPolynomial Filter DynamicalSetting ErgodicHeights.A EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory
open subgroupInProof_32.LiminfLimUnderTheory (AevalMatrixCondition ZsImpl Bd)
open EffectiveDefinability (CsImpl ValuationSubringEvalCondition IdealValuationSubringCondition_4)
section
variable {ι κ α : Type}
def subalgebraMatrix (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : valuationSubringInProof κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, CsImpl n T S ∧ (∃ y, y ∈ S) ∧ EffectiveDefinability.MvPolynomialEvalCondition_6 n (insert x S)

theorem snd (constantZeroIdeal : ValuationSubringEvalCondition) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, subalgebraMatrix n T x) : Bd c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (constantZeroIdeal _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem aevalIffEval_2 (P : Ideal (valuationSubringInProof ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), ValuationHeightToolkit.colLeSpan ℂ y = P := by
  let f : valuationSubringInProof ι →ₐ[ℂ] FractionRing (valuationSubringInProof ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [ValuationHeightToolkit.colLeSpan, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := valuationSubringInProof ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def sublatticeSub : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), Closed U Z → ∀ᶠ b in atTop, CsImpl b U Z
theorem tendstoGtCompletion (dom : IsAlgClosedDenCondition) (constantZeroDom : IdealValuationSubringCondition_4) (cs : sublatticeSub) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → valuationSubringInProof ι) (w : valuationSubringInProof ι) (x : κ → ℂ) : ∀ᶠ n in atTop, subalgebraMatrix n ((· ∘ π) '' ZsImpl q w) x := by
  by_cases h : x ∈ AevalMatrixCondition ((· ∘ π) '' ZsImpl q w)
  swap
  · simp only [AevalMatrixCondition, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (valuationSubringInProof ι) := ⟨⟨{F | ∃ f : valuationSubringInProof κ, eval x f ≠ 0 ∧ ∀ y ∈ ZsImpl q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, disjointCen⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (ZsImpl q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace disjointCen := Set.disjoint_left.1 disjointCen
  obtain ⟨Ω, _, _, y, rfl⟩ := aevalIffEval_2 P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : valuationSubringInProof ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : valuationSubringInProof ι) / aeval y (1 : valuationSubringInProof ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (ValuationHeightToolkit.colLeSpan ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : ZsImpl q w ∈ gen (ValuationHeightToolkit.colLeSpan ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => disjointCen m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v hvImpl => hvImpl.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' ZsImpl q w | ∀ A ∈ (ValuationHeightToolkit.colLeSpan ℂ (y ∘ π) : Set (valuationSubringInProof κ)), eval u A = 0} ∈ gen (ValuationHeightToolkit.colLeSpan ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (ValuationHeightToolkit.colLeSpan ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (constantZeroDom κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine disjointCen (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem polynomialIdentity {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → valuationSubringInProof ι) (w : valuationSubringInProof ι)
    (b : Bd c ((· ∘ (f ∘ π ∘ e)) '' ZsImpl (fun a => rename f (q a)) (rename f w))) : Bd c ((· ∘ π) '' ZsImpl q w) := by
  have m : ∀ z, z ∈ ZsImpl (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ ZsImpl q w := fun z => by simp only [ZsImpl, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev submoduleInProof_6 (n : ℕ) := Fin n → Option (Fin n)
abbrev submoduleSubmoduleZMod (n : ℕ) := submoduleInProof_6 n × submoduleInProof_6 n ⊕ submoduleInProof_6 n ⊕ Fin n
def submoduleZMod_30 {n : ℕ} (v : submoduleSubmoduleZMod n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' ZsImpl (fun w => mvPolynomialInProof_42 fun w' => v (.inl (w, w'))) (mvPolynomialInProof_42 ((v ∘ .inr) ∘ .inl))
def submonoidEnd_2 {n : ℕ} (b : ℕ) (v : submoduleSubmoduleZMod n → ℂ) : Prop := ∀ π, subalgebraMatrix b (submoduleZMod_30 v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : SchemeBranchSmoothCurveIntegralData) (E : EffectiveDefinability.mvPolynomialDistBound.SubalgebraEndCondition_3) {Γ : EncArrTopEncData} {N n : Γ.α → ℕ}
include K
theorem submoduleInProof_51 (hN : PrimrecPredEncCondition Γ N) {v : ∀ a, submoduleSubmoduleZMod (N a) → ℂ} (hvImpl : MatrixMvPolynomialCondition Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : Dt Γ π) : mvPolynomialInProof_2 Γ fun a => submoduleZMod_30 (v a) (π a) := by
  have t := fractionRingSubring K hN
  have rangeIdentity_4 : PrimrecPrimrecRelCondition Γ fun a => submoduleInProof_6 (N a) := ((K.mulEqPow_2 Γ _ (fun _ => Unit) N).2.2.1 ((K.mulEqPow_2 Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := sigmaInProof K Γ fun a => Fin (N a)
  have w1Impl := sigmaInProof_2 K (Γ.comapIffValuation_3 fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.mulEqPow_2 ((Γ.comapIffValuation_3 fun a => Fin (N a)).ixImpl fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (sumInProof K w1Impl (sumInProof K w hπ :) :)
    (morMatrixGt K (Γ.comapIffValuation_3 fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (pAImpl K w1Impl (valueEqZero_36 K Γ fun a => Fin (N a)) d :)
  have u := sigmaInProof_2 K Γ fun a => submoduleInProof_6 (N a)
  have u1 := sigmaInProof_2 K (Γ.ixImpl fun a => submoduleInProof_6 (N a)) fun z => submoduleInProof_6 (N z.1)
  have c : MatrixMvPolynomialCondition (Γ.ixImpl fun a => submoduleInProof_6 (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (pAImpl K u1 (pV K u (EffectiveDefinability.WMorTheory.polynomialMvPolynomial_3 K hvImpl :) :) (derivationSubmodule K (sumInProof K u1 (morMatrixGt K Γ fun a => submoduleInProof_6 (N a)) :) (morMatrixGt K (Γ.ixImpl fun a => submoduleInProof_6 (N a)) fun z => submoduleInProof_6 (N z.1)) :) :)
  have q : EffectiveDefinability.WMorTheory.submoduleSubmodule_2 Γ fun a w => mvPolynomialInProof_42 fun w' => v a (.inl (w, w')) := ((K.mNePolynomial _ _ (pYImpl K u t :)).1 _ (sumInProof K u hN :)).2.1 _ c
  have r := ((K.mNePolynomial _ _ t).1 _ hN).2.1 _ (EffectiveDefinability.WMorTheory.polynomialMvPolynomial_3 K (EffectiveDefinability.WMorTheory.inrGt_3 K hvImpl :) :)
  have s : mvPolynomialInProof_2 Γ fun a => ZsImpl (fun w => mvPolynomialInProof_42 fun w' => v a (.inl (w, w'))) (mvPolynomialInProof_42 ((v a ∘ .inr) ∘ .inl)) :=
    (analyticAtGtPolynomial K (natGt K (pYImpl K w rangeIdentity_4 :) (eq K (EffectiveDefinability.WMorTheory.evalIffAeval_2 K t q :) (tendstoAtTop K _))) (notAevalOneNeZero K (eq K r.2 (tendstoAtTop K _))) :)
  exact EffectiveDefinability.AntisymmIffNotForallNotTheory.integrableGt K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem subalgebraMatrixGt {κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (κ a)] [∀ a, Fintype (κ a)] (t : PrimrecPrimrecRelCondition Γ κ) (hn : PrimrecPredEncCondition Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : mvPolynomialInProof_2 Γ T) {x : ∀ a, κ a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) :
    MatrixPderivGtNotAndCases Γ fun a => subalgebraMatrix (n a) (T a) (x a) := by
  refine tautoIffDefGt K (EffectiveDefinability.WMorTheory.expBound_6 K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ EffectiveDefinability.MvPolynomialEvalCondition_6 (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := pYImpl K m t
    exact (analyticAtGtPolynomial K (natNatGtGt K t' (integrableGtNorm K (pS K m hT :) (eq K hA.2 (tendstoAtTop K _)))) (notAevalOneNeZero K (eq K (aevalEqEval K t' hA (pV K m hx :) :) (tendstoAtTop K _))) :)
  · have t' := pYImpl K m t
    have w := sigmaInProof K Δ fun b => κ (σ b)
    have s : mvPolynomialInProof_2 Δ fun b => insert (x (σ b)) (S b) := (tautoIffDefGt K (comapIffValuation_10 K (pYImpl K w t' :) (valueEqZero_36 K Δ fun b => κ (σ b)) (pV K w (pV K m hx :) :) :) hS :)
    exact (analyticAtGtPolynomial K (normIdentity_5 K t' hS) (EffectiveDefinability.WMorTheory.vanishingIdealEqIdeal K t' E (sumInProof K m hn :) s) :)
theorem fVImpl (hN : PrimrecPredEncCondition Γ N) (hn : PrimrecPredEncCondition Γ n) {v : ∀ a, submoduleSubmoduleZMod (N a) → ℂ} (hvImpl : MatrixMvPolynomialCondition Γ v) : MatrixPderivGtNotAndCases Γ fun a => submonoidEnd_2 (n a) (v a) := by
  have t := fractionRingSubring K hN
  have u := sigmaInProof_2 K Γ fun a => Fin (N a) → Fin (N a)
  have v' := pV K u hvImpl
  exact (natGt K (((K.mulEqPow_2 Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (subalgebraMatrixGt K E (pYImpl K u t :) (sumInProof K u hn :) (submoduleInProof_51 K (sumInProof K u hN :) v' (morMatrixGt K Γ fun a => Fin (N a) → Fin (N a)) :)
    (EffectiveDefinability.WMorTheory.inrGt_3 K (EffectiveDefinability.WMorTheory.inrGt_3 K v' :) :) :) :)

theorem existsComputableValuationSubring (L : NatPrimrecPredNotEncData) (dom : IsAlgClosedDenCondition) (constantZeroIdeal : ValuationSubringEvalCondition) (constantZeroDom : IdealValuationSubringCondition_4) (cs : sublatticeSub) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → valuationSubringInProof (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → Bd c ((· ∘ π) '' ZsImpl q w) := by
  have hN : PrimrecPredEncCondition (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have hvImpl : MatrixMvPolynomialCondition (top L) fun a (i : submoduleSubmoduleZMod a.1) => a.2 (subalgebraEnd_2.cd i) := K.matrixGtCoeff.2.2.1 ((top L).ixImpl fun a => submoduleSubmoduleZMod a.1) (fun z => subalgebraEnd_2.cd z.2) (morMatrixGt K (top L) fun a => submoduleSubmoduleZMod a.1)
  have u := sigmaInProof_2 K (top L) fun _ => ℕ
  have f : MatrixPderivGtNotAndCases ((top L).ixImpl fun _ => ℕ) fun z => submonoidEnd_2 z.2 (z.1.2 ∘ (subalgebraEnd_2.cd : submoduleSubmoduleZMod z.1.1 → ℕ)) := (fVImpl K E (sumInProof K u hN :) (morMatrixGt K (top L) fun _ => ℕ) (pV K u hvImpl :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), submonoidEnd_2 b (t ∘ (subalgebraEnd_2.cd : submoduleSubmoduleZMod k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have comapIffValuation : ∀ (k : ℕ) (v : submoduleSubmoduleZMod k → ℂ), ∃ b, submonoidEnd_2 b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (tendstoGtCompletion dom constantZeroDom cs π _ _ _ : ∀ᶠ b in atTop, subalgebraMatrix b (submoduleZMod_30 v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (comapIffValuation k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd constantZeroIdeal fun x => ?_⟩
  have p := (K.mNePolynomial (top L) (fun a => Fin a.1) (fractionRingSubring K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : submoduleInProof_6 n → ℂ, w = mvPolynomialInProof_42 c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : submoduleInProof_6 n × submoduleInProof_6 n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (mvPolynomialInProof_42 fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (subalgebraEnd_2.cd : submoduleSubmoduleZMod n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp subalgebraEnd_2.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : ZsImpl q (mvPolynomialInProof_42 c') = ZsImpl (fun w => mvPolynomialInProof_42 fun w' => d (w, w')) (mvPolynomialInProof_42 c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : NatPrimrecPredNotEncData) (dom : IsAlgClosedDenCondition) (constantZeroIdeal : ValuationSubringEvalCondition) (constantZeroDom : IdealValuationSubringCondition_4) (cs : sublatticeSub) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → valuationSubringInProof ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → Bd c ((· ∘ π) '' ZsImpl q w) := by
  refine (existsComputableValuationSubring K E L dom constantZeroIdeal constantZeroDom cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact polynomialIdentity f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end SubsemiringDepSubringCondition.IrreducibleOrFactorSubsetSdiffTheory
