import P.ShafarevichVarieties.EffectiveDefinability.EncArr

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.ArrNatModTheory
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.subalgebraInProof_5.subalgebraEnd_2 Primrec
theorem mulIdentity_453 (t u : ℕ → ℂ) (n : ℕ) : normLeBoundedContinuousFunction t u (2 * n) = t n := by rw [normLeBoundedContinuousFunction, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem addIdentity_1091 (t u : ℕ → ℂ) (n : ℕ) : normLeBoundedContinuousFunction t u (2 * n + 1) = u n := by rw [normLeBoundedContinuousFunction, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem symDistinct : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem existsMvPolynomialAeval_2 (L : NatPrimrecPredNotEncData) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.supportEqAlgebraMap _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (symDistinct.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (symDistinct.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → normLeBoundedContinuousFunction t u (2 * p k) = normLeBoundedContinuousFunction t u (2 * q k) + normLeBoundedContinuousFunction t u (2 * 0 + 1)) ↔ _
  simp only [mulIdentity_453, addIdentity_1091]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} (h : EncPrimrecCondition Γ Δ σ) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)]
include h
theorem subringIdealSpanGt : EncPrimrecCondition (Γ.comapIffValuation_3 ι) (Δ.comapIffValuation_3 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, subringInProof_22, hg⟩, v, idealSpan, hvImpl⟩ := h
  refine ⟨e, ⟨g, subringInProof_22, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (symDistinct.comp (idealSpan.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show normLeBoundedContinuousFunction (Γ.arr (σ z.1)) _ n = normLeBoundedContinuousFunction (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, mulIdentity_453, normLeBoundedContinuousFunction, if_pos c, hvImpl]
    rfl
  · rw [if_neg c, normLeBoundedContinuousFunction, normLeBoundedContinuousFunction, if_neg c, if_neg c]
theorem subringIdealSpanGt_2 {P : Γ.α → Prop} (p : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, subringInProof_22, hg⟩, v, idealSpan, hvImpl⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.supportEqAlgebraMap P' g v (e.symm.subst (motive := fun L : NatPrimrecPredNotEncData => L.G P') a) subringInProof_22 idealSpan, fun x => (b _).trans (congrArg₂ P' (hg x) (hvImpl x)).to_iff⟩
theorem matrixGt_95 {F : Γ.α → ℂ} (p : matrixInProof_24 Γ F) : matrixInProof_24 Δ fun b => F (σ b) := subringIdealSpanGt_2 (subringIdealSpanGt h fun _ => Unit) p
theorem subringXIdentityGt {v : ∀ a, ι a} (p : Dt Γ v) : Dt Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, subringInProof_22, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp subringInProof_22, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem xIdentity_2 : SigmaCondition := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (symDistinct.comp snd).to₂, fun z => funext fun n => (mulIdentity_453 _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, existsMvPolynomialAeval_2 Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (symDistinct.comp (succ.comp (symDistinct.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, subringXIdentityGt h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, subringIdealSpanGt h ι, fun P => subringIdealSpanGt_2 h, fun F => matrixGt_95 h, ?_, ?_,
      fun v => subringXIdentityGt h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, subringXIdentityGt h _ a, fun x => b _⟩, matrixGt_95 (subringIdealSpanGt h ι) c⟩⟩⟩
  · simp only [mulIdentity_453, addIdentity_1091, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, idealSpan, hvImpl⟩ := h.2.2
    obtain ⟨-, ⟨g, subringInProof_22, hg⟩, w, finrankEqSubmodule, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (finrankEqSubmodule.comp fst (idealSpan.comp (subringInProof_22.comp fst) snd)).to₂, fun b => (hvImpl _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, subringInProof_22, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp subringInProof_22 pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, subringInProof_22, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp subringInProof_22, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, subringInProof_22, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp subringInProof_22, pm.comp₂ (subringInProof_22.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end EffectiveDefinability.ArrNatModTheory
