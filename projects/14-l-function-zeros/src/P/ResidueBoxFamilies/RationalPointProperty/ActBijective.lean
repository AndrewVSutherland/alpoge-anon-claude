module

public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RampProfiles.FamZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.ProdShearAddGroupTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem yIdentity_10 {Γ : Type} [Fintype Γ] {ξ finiteIndexInProof : FamImpl w Γ} (h : ∀ X, ξ.Y X = finiteIndexInProof.Y X) : ξ = finiteIndexInProof := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := finiteIndexInProof
  obtain rfl : Y = Y' := funext h
  rfl

theorem aevalIffIdentity_18 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : FamImpl w Γ) :
    distDistBound ρ φ ξ = add ξ (distDistBound ρ φ (aevalIff : FamImpl w Γ)) :=
  yIdentity_10 fun X => by
    show ξ.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (fun o => φ (X o)))
    rw [RadialMetricAction.xIdentity]

theorem actInProof_17 {Γ Δ Θ carrierInProof : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype carrierInProof] {act : Γ → Δ → Γ}
    {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → carrierInProof)
    (b : carrierInProof → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (distDistBound ρ φ ξ) (distDistBound ρ ψ y) δ := by
  rw [aevalIffIdentity_18 ρ φ ξ, aevalIffIdentity_18 ρ ψ y]
  have h' := eNNRealBound h (actAevalIff h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem bijectiveGt_3 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zMod_2 a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => zMod_2 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem bijectiveGtAdd_3 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem bijectiveGtAdd_2 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem zModEqAdd_21 {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have hvImpl : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [hvImpl]; exact h), hvImpl]

theorem cardCongrSubtypeEquiv {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : SubmoduleCondition_3 f) : SubmoduleCondition_3 fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem comapSubmodule_18 {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : FamImpl w (∀ α, ZMod (q α))} {η : FamImpl w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : SubmoduleCondition_3 f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : SubmoduleCondition_3 g) {act' zModSubmoduleCondition : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => zModSubmoduleCondition a d)
    (hcomm : ∀ a d, f (act' a d) = zMod_2 (f a) (g d)) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => zModSubmoduleCondition p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le zModSubmoduleCondition (FamilyOperations.comapSubmodule f hf y) (FamilyOperations.comapSubmodule g hg η) (δ + e + Λ * toFunToLex τ S) := by
  have h1 := actGt h hg
  have h2 := ActHcommTheory.actComapSubmodule h1 hf h' hcomm
  exact actInProof_9 h2 h'' isSymmInProof_32 hτ₁ (by convert hτ) (comapSubmodule_4 hf hmodImpl)

section ZModCarrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def zMod_231 (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((zMod_2 d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((zMod_2 x d.1 α).val : ZMod (q α))

def zMod_217 (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (zMod_2 a.1 d.1, a.2 + zMod_231 d a.1)

def zMod_215 (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((zMod_2 d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((zMod_2 x d.2 α).val : ZMod (q α))

def zMod_235 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + zMod_215 d a.2, zMod_2 a.2 d.2)

theorem zModGt_91 :
    SubmoduleCondition_3 fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_2 v.2 v.1 :=
  cardCongrSubtypeEquiv (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    toFunInvFunMap

theorem zModGt_104 :
    SubmoduleCondition_3 fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_2 v.1 v.2 :=
  cardCongrSubtypeEquiv ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) toFunInvFunMap

set_option maxHeartbeats 800000 in
theorem zModGt_89 {y : FamImpl w (∀ α, ZMod (q α))} {η : FamImpl w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (zMod_2 a.1 d.1, zMod_2 a.2 d.2))
      (famZMod_5 1 q' y) (famZMod_5 1 q₁' η) (δ + e + Λ * toFunToLex τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_217 a d :=
    fun d => bijectiveGtAdd_3 (bijectiveGt_3 d.1) (zMod_231 d)
  have hbImpl : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (zMod_2 a.1 d.1, zMod_2 a.2 d.2) :=
    fun d => (bijectiveGt_3 d.1).prodMap (bijectiveGt_3 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), zMod_2 (zMod_217 a d).2 (zMod_217 a d).1 = zMod_2 (zMod_2 a.2 a.1) (zMod_2 d.2 d.1) := by
    intro a d
    funext α
    simp only [zMod_217, zMod_231, zMod_2, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (zMod_2 p.1.1 p.2.1, zMod_2 p.1.2 p.2.2) ≠ zMod_217 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [zMod_217, zMod_231, zMod_2, Pi.add_apply]
      rw [zModEqAdd_21 _ _ (hno α).2, zModEqAdd_21 _ _ (hno α).1]
      push_cast
      ring)
  have hc := comapSubmodule_18 h hmodImpl (zModGt_91 (q := q) (q' := q')) (zModGt_91 (q := q₁) (q' := q₁')) hb' hbImpl hcomm
    isSymmInProof_32 hτ₁ hsub
  rw [show famZMod_5 1 q' y = distDistBound 1 Prod.snd (FamilyOperations.comapSubmodule _ (zModGt_91 (q := q) (q' := q')) y) from
      yIdentity_10 fun _ => rfl,
    show famZMod_5 1 q₁' η = distDistBound 1 Prod.snd (FamilyOperations.comapSubmodule _ (zModGt_91 (q := q₁) (q' := q₁')) η) from
      yIdentity_10 fun _ => rfl]
  exact actInProof_17 hc 1 Prod.snd Prod.snd (fun e a => zMod_2 a e) (fun e => (bijectiveGt_3 e).1) fun _ _ => rfl

theorem zModRestrict {y : FamImpl w (∀ α, ZMod (q α))} {η : FamImpl w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le zMod_2 (restrictImpl 1 q' y) (restrictImpl 1 q₁' η) (δ + e + Λ * toFunToLex τ S) :=
  pushInProof_4 (fun d => bijectiveGt_3 d) (fun _ _ => rfl) (zModGt_89 h hmodImpl isSymmInProof_32 hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem zModGt_87 (θ : ℝ≥0) {y : FamImpl w (∀ α, ZMod (q α))} {η : FamImpl w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (zMod_2 a.1 d.1, zMod_2 a.2 d.2))
      (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y)) (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q₁' η))
      (δ + e + Λ * toFunToLex τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_235 a d :=
    fun d => bijectiveGtAdd_2 (bijectiveGt_3 d.2) (zMod_215 d)
  have hbImpl : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (zMod_2 a.1 d.1, zMod_2 a.2 d.2) :=
    fun d => (bijectiveGt_3 d.1).prodMap (bijectiveGt_3 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), zMod_2 (zMod_235 a d).1 (zMod_235 a d).2 = zMod_2 (zMod_2 a.1 a.2) (zMod_2 d.1 d.2) := by
    intro a d
    funext α
    simp only [zMod_235, zMod_215, zMod_2, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (zMod_2 p.1.1 p.2.1, zMod_2 p.1.2 p.2.2) ≠ zMod_235 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [zMod_235, zMod_215, zMod_2, Pi.add_apply]
      rw [zModEqAdd_21 _ _ (hno α).2, zModEqAdd_21 _ _ (hno α).1]
      push_cast
      ring)
  have hc := comapSubmodule_18 h hmodImpl (zModGt_104 (q := q) (q' := q')) (zModGt_104 (q := q₁) (q' := q₁')) hb' hbImpl hcomm
    isSymmInProof_32 hτ₁ hsub
  rw [show famZMod_7 θ q' y = distDistBound θ Prod.snd (FamilyOperations.comapSubmodule _ (zModGt_104 (q := q) (q' := q')) y) from
      yIdentity_10 fun _ => rfl,
    show famZMod_7 θ q₁' η = distDistBound θ Prod.snd (FamilyOperations.comapSubmodule _ (zModGt_104 (q := q₁) (q' := q₁')) η) from
      yIdentity_10 fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => zMod_2 a e :=
    fun e => (bijectiveGt_3 e).1
  have h1 := actInProof_17 hc θ Prod.snd Prod.snd (fun e a => zMod_2 a e) hb fun _ _ => rfl
  have h2 := actInProof_17 h1 2 Prod.fst Prod.fst (fun e a => zMod_2 a e) hb fun _ _ => rfl
  have h3 := actInProof_17 h2 2 Prod.snd Prod.snd (fun e a => zMod_2 a e) hb fun _ _ => rfl
  exact actUnivCard h3 2

theorem zModFamZMod (θ : ℝ≥0) {y : FamImpl w (∀ α, ZMod (q α))} {η : FamImpl w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le zMod_2 (famZMod_2 θ q' y) (famZMod_2 θ q₁' η) (δ + e + Λ * toFunToLex τ S) :=
  pushInProof_4 (fun d => bijectiveGt_3 d) (fun _ _ => rfl) (zModGt_87 θ h hmodImpl isSymmInProof_32 hτ₁ hτ)

theorem zModGt_67 (θ : ℝ≥0) {y : FamImpl w (∀ α, ZMod (q α))} {η : FamImpl w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (zMod_2 a.1 d.1, zMod_2 a.2 d.2))
      (ResidueFamilyEstimates.famZMod_4 θ q' y) (ResidueFamilyEstimates.famZMod_4 θ q₁' η) (δ + e + Λ * toFunToLex τ S) :=
  actUnivCard (actInProof_17 (zModGt_87 θ h hmodImpl isSymmInProof_32 hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => zMod_2 a e)
    (fun e => (bijectiveGt_3 e).1) fun _ _ => rfl) θ

end ZModCarrier

end ArtinLSeries.ResidueFamilyEstimates.ProdShearAddGroupTheory
