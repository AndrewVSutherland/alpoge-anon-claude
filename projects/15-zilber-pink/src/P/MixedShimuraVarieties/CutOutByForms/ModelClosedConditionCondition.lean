import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.CutOutByForms.ForallMemImageGood

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.R2Impl
open SiegelModularVarieties MvPolynomial Finset MixedSiegelBounds SiegelOptimalBounds SiegelOptimalBounds.U.SubringContainsSpecialLinear_4
open OptimalSubvarieties.matrixInProof_45 (morSubalgebraEndGt)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {subMembershipSubalgebra : Set P → Prop} {V : Set P}

def ModelClosedConditionCondition_3 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 subMembershipSubalgebra b f, F.ModelInProof X θ 𝒯 → F.Subvariety X (F.isHomogeneousIdentity θ) X → PureShimuraBounds.ContainsSpecialLinearImpl b →
  Fintype.card κ ≤ b → MvPolynomialUnivCondition θ (F.dim X (F.isHomogeneousIdentity θ) X) b X → Monotone f → (∀ x, PureShimuraBounds.A 1 x ≤ f x) → ClosedConditionDimCondition_3 X θ subMembershipSubalgebra f →
    UnivSubmoduleCondition X θ subMembershipSubalgebra fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem monoModel {ω ω' : ℕ} (h : NcardUnivCondition_2 Y θ subMembershipSubalgebra ω V) (l : ω ≤ ω') : NcardUnivCondition_2 Y θ subMembershipSubalgebra ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.MvPolynomialUnivCondition.mono (h.2.2 W o) l⟩
theorem powGt_75 (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) (evalEqSuccAbove : F.Subvariety Y (F.isHomogeneousIdentity θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : ContainsSpecialLinearImpl b) (hn : Fintype.card κ ≤ b)
    (hd : MvPolynomialUnivCondition θ (F.dim Y (F.isHomogeneousIdentity θ) Y) b Y) (f1 : Monotone f) (pairIdentity : ∀ x, x ≤ f x) (mulIdentity_5 : ClosedConditionDimCondition_3 Y θ subMembershipSubalgebra f) :
    UnivSubmoduleCondition Y θ subMembershipSubalgebra fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.cardInProof_33 fx hM evalEqSuccAbove (Nat.add_le_add_right hn 2) (A.MvPolynomialUnivCondition.mono hd (Nat.le_add_right b 2))
  have b1Impl : (b + 2) ^ A.kkImpl (Fintype.card κ) + 1 ≤ E 1 b := integralBoundEqMin hb (Le.add (Le.pow (Le.add (.subInProof_2 le_rfl) .ackBound)
    (Le.mul (Le.pow .ackBound (Le.mul (Le.add (.subInProof_2 hn) .ackBound) (Le.add (.subInProof_2 hn) .ackBound))) (Le.pow (Le.add (.subInProof_2 hn) .ackBound) .ackBound))) .ackBound)
  generalize (b + 2) ^ A.kkImpl (Fintype.card κ) = b₀ at hE b1Impl
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have hLogEqLogNatCastNonneg_3 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (stepIffWIdentityLe 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (rBound 1 x).trans (pairIdentity _)
  have b2Impl := rBound 1 b
  have u := ackBound hb hn hLogEqLogNatCastNonneg_3 f2 (b2Impl.trans (Nat.le_add_left _ δ))
  have b0Impl : 65536 ≤ b := hb
  have sY : ∀ W, F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q1Impl q2Impl q3Impl using fun W (h : F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W) => coneImpl fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, ModularOptimalSubvarieties.subringInProof_3 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a4Impl =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a4Impl W h l⟩⟩
  obtain ⟨t1, t2, t3Impl⟩ := ModularOptimalSubvarieties.replaceLeSelfPowMap (ModularOptimalSubvarieties.relLiftMap ModularOptimalSubvarieties.genSubmodule ModularOptimalSubvarieties.liftInProof_9) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W}) (by omega) (by omega) hLogEqLogNatCastNonneg_3 f2 (Set.forall_mem_image.2 q1Impl) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w1Impl, w2Impl⟩ := ex
      obtain ⟨τ, hτ⟩ := w1Impl.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := existsIdealMvPolynomial fx hM hE (b1Impl.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ w1Impl hτ) w2Impl.le
        (q3Impl _ w1Impl)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1Impl, k2Impl⟩, -⟩, ⟨σ, s1, s2⟩, s3Impl⟩ := mulIdentity_5 _ V' v1 (A.MvPolynomialUnivCondition.mono (morSubalgebraEndGt v3) (rBound 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2Impl).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2Impl.totalDegree_le.trans k1Impl)) (by omega) fun W h l => (q3Impl W h Θ k k2Impl).2 ?_
        have c1 : W ⊆ V' := gNeSpan v1.1 h.1.1 fun Q k a b => (q3Impl W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine s3Impl W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (xLeY (q2Impl W h) (q3Impl W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2Impl⟩, -⟩ := g1 P a
        exact (v2 P k k2Impl).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1Impl, k2Impl⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2Impl.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (q3Impl W h P k k2Impl).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.Subvariety Y (F.isHomogeneousIdentity θ) W → F.Subvariety Y (F.isHomogeneousIdentity θ) W' → SrcCompatAevalIffTgtData θ e r W → SrcCompatAevalIffTgtData θ e r W' → W = W' := fun a b c d =>
    (gNeSpan b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (gNeSpan a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W} := fun W h W' h' z => eq h.1 h'.1 (q3Impl W h) (z ▸ q3Impl W' h')
  have primrecGtUnpair : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (rBound 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u primrecGtUnpair ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := existsIdealMvPolynomial fx hM hE (b1Impl.trans ((Nat.le_add_left _ _).trans primrecGtUnpair)) e (q1Impl W h) (ModularOptimalSubvarieties.R.unfoldInProof_5
    ((Nat.le_self_pow (by positivity) _).trans u) (t3Impl _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (q3Impl W h)
  · exact absurd (a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (q3Impl W h) v2
    exact morSubalgebraEndGt v3

theorem traceIdentity_3 (fx : subgroupRingAut) : ModelClosedConditionCondition_3 := fun P κ _ Y θ 𝒯 subMembershipSubalgebra b f hM evalEqSuccAbove hb hn hd f1 f2 mulIdentity_5 δ V c => by
  have pairIdentity : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have b0Impl : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (ackBound_13 (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le pairIdentity
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((stepIffWIdentityLe 1 (f1 ((stepIffWIdentityLe 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine monoModel (powGt_75 fx hM evalEqSuccAbove hb hn hd f1 pairIdentity mulIdentity_5 δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (pairIdentity _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.subInProof_2 (le_self_add.trans (pairIdentity _))) (.subInProof_2 ((e b le_rfl).trans (f1 le_add_self)))
  exact (integralBoundEqMin (le_trans b0Impl l) h).trans ((e _ l).trans (pairIdentity _))
theorem existsDim_4 (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) (h : F.Subvariety Y (F.isHomogeneousIdentity θ) V) : ∃ ω, MvPolynomialUnivCondition θ (F.dim Y (F.isHomogeneousIdentity θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.isHomogeneousIdentity θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.MvPolynomialRenameCondition (F.existsDifferentiableOnMetric θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.submoduleMatrix_25 κ _ (((fx.coeffX_3 _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.coeffX_2 _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, mvPolynomialIsHomogeneous_2 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), isHomogeneousTotalDegree _ _, evalEqZero_98 (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (aevalIff_30 (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem existsExistsDimImage (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) (h : {W | F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W}.Finite) : ∃ ω, NcardUnivCondition_2 Y θ subMembershipSubalgebra ω V := by
  choose! ω d using fun W (o : F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W) => existsDim_4 fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.MvPolynomialUnivCondition.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem submoduleMatrixBiUnion (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) (z : F.ClosedConditionCondition_2 Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra) (h : F.ClosedImpl Y (F.isHomogeneousIdentity θ) V) :
    {W | F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W}.Finite := by
  obtain ⟨-, n2Impl, toNNRealSubmodule, -⟩ := fx.submoduleMatrix_13 _ _ _ (fx.coeffX_2 _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := n2Impl V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (toNNRealSubmodule _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end MixedShimuraBounds.R2Impl
