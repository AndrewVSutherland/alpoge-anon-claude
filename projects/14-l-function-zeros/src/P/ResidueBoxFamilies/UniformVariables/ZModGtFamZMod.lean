module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActAct
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard
public import P.ResidueBoxFamilies.UniformVariables.ComapSubmodule3
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProdSubtypeFstEquivSubtypeProdCardTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.ValAddOfLtValCastOfLtTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]

open Classical in
private theorem univIdentity_45 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : SubmoduleCondition_3 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem cardEqFintypeCardCardSubtype_2 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : SubmoduleCondition_3 f) (hg : SubmoduleCondition_3 g) : SubmoduleCondition_3 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := univIdentity_45 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem toFunInvFun_6 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Γ'} {g : Δ → Δ'} (hf : SubmoduleCondition_3 f) (hg : SubmoduleCondition_3 g) : SubmoduleCondition_3 (Prod.map f g) := by
  intro c
  have e : {x : Γ × Δ // Prod.map f g x = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), by ext <;> simp [y.1.2, y.2.2]⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod]
  have := hf c.1; have := hg c.2
  calc Nat.card {a // f a = c.1} * Nat.card {b // g b = c.2} * (Fintype.card Γ' * Fintype.card Δ')
      = (Nat.card {a // f a = c.1} * Fintype.card Γ') * (Nat.card {b // g b = c.2} * Fintype.card Δ') := by ring
    _ = _ := by rw [hf c.1, hg c.2]

private theorem equivPiSplitAtGt {Γ : σ → Type} [∀ α, Fintype (Γ α)] (α : σ) :
    SubmoduleCondition_3 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

open Classical in
private theorem univFilter_3 (n m : ℕ) [NeZero n] [NeZero m] (hnm : n ≤ m) :
    (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val).card ≤ n * n := by
  have hsub : (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val) ⊆
      (Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
    have := ZMod.val_lt z.1
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  refine Nat.mul_le_mul_left _ ?_
  have hinj : Set.InjOn (fun a : ZMod m => a.val - (m - n))
      (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val : Finset (ZMod m)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    exact ZMod.val_injective m (by omega)
  have := Finset.card_le_card_of_injOn (fun a : ZMod m => a.val - (m - n)) (t := Finset.range n)
    (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_range, Set.mem_Iio]
      have := ZMod.val_lt a
      omega) hinj
  simpa using this

private theorem expLePow {c s n m N : ℝ} (hn : 0 < n) (hm : 0 < m) (h : c * (n * m) = s * N)
    (hs : s ≤ n * n) (hN : 0 ≤ N) : c ≤ n / m * N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have : n * (c * m) ≤ n * (n * N) := by nlinarith
  exact le_of_mul_le_mul_left this hn


omit [Fintype σ] [DecidableEq σ] in
private theorem zModIdentity_262 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (B : ∀ α, ZMod (Q₀ α)) (B' : ∀ α, ZMod (Q α)) (Z : ∀ α, ZMod (q α)) (X : ∀ α, ZMod (q' α)) (α : σ)
    (h1 : (Z α).val + (X α).val < q α) (h2 : (B' α).val + (X α).val < Q α) :
    zMod_2 (zMod_2 B B') (zMod_2 Z X) α = zMod_2 (zMod_2 B Z) (zMod_2 B' X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (Z α + (((X α).val : ℕ) : ZMod (q α))).val = (Z α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (B' α + (((X α).val : ℕ) : ZMod (Q α))).val = (B' α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [zMod_2, e1, e2]
  push_cast
  ring

open Classical in
theorem univLeCard_15 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) ×
        ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        zMod_2 (zMod_2 p.2.1.1 p.2.1.2) (zMod_2 p.2.2.1 p.2.2.2) ≠
          zMod_2 (zMod_2 p.2.1.1 p.2.2.1) (zMod_2 p.2.1.2 p.2.2.2)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card Unit *
        Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
        Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) := by
  set Ω := Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  set N : ℝ := Fintype.card Unit * Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
    Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  have hN : (Fintype.card Ω : ℝ) = N := by
    simp only [Ω, N, Fintype.card_prod]; push_cast; ring
  let w1Impl : σ → Finset Ω := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.1 α).val + (p.2.2.2 α).val
  let w2Impl : σ → Finset Ω := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1.2 α).val + (p.2.2.2 α).val
  have hsub : (Finset.univ.filter fun p : Ω =>
        zMod_2 (zMod_2 p.2.1.1 p.2.1.2) (zMod_2 p.2.2.1 p.2.2.2) ≠
          zMod_2 (zMod_2 p.2.1.1 p.2.2.1) (zMod_2 p.2.1.2 p.2.2.2)) ⊆
      Finset.univ.biUnion fun α => w1Impl α ∪ w2Impl α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, w1Impl, w2Impl,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact zModIdentity_262 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
  have inlInr : 0 ≤ N := by positivity
  have hqqImpl : ∀ α, q' α ≤ q α := fun α => by
    have h := hq α
    have : (q' α : ℝ) ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have hqQ : ∀ α, q' α ≤ Q α := fun α => by
    have h := hQ α
    have : (q' α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have hw1 : ∀ α, ((w1Impl α).card : ℝ) ≤ (q' α / q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (q α) := fun p => (p.2.2.2 α, p.2.2.1 α)
    have hb : SubmoduleCondition_3 f :=
      cardEqFintypeCardCardSubtype_2 (cardEqFintypeCardCardSubtype_2 (cardEqFintypeCardCardSubtype_2 (toFunInvFunMap (Φ := Unit)) toFunInvFunMap)
        (FamilyOperations.uniqueApplySymmApply (Equiv.prodComm (∀ β, ZMod (q β)) (∀ β, ZMod (q' β)))))
        (toFunInvFun_6 (equivPiSplitAtGt (Γ := fun β => ZMod (q' β)) α)
          (equivPiSplitAtGt (Γ := fun β => ZMod (q β)) α))
    have hc := univIdentity_45 hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := univFilter_3 (q' α) (q α) (hqqImpl α)
    have hc2Impl : ((w1Impl α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [w1Impl, f])
    exact expLePow (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) hc2Impl (by exact_mod_cast hw) inlInr
  have hw2Impl : ∀ α, ((w2Impl α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (Q α) := fun p => (p.2.2.2 α, p.2.1.2 α)
    have hb : SubmoduleCondition_3 f :=
      cardEqFintypeCardCardSubtype_2 (cardEqFintypeCardCardSubtype_2 (cardEqFintypeCardCardSubtype_2 (toFunInvFunMap (Φ := Unit))
          (toFunInvFun_6 (toFunInvFunMap (Φ := ∀ β, ZMod (Q₀ β))) (toFunInvFunMap (Φ := ∀ β, ZMod (q β)))))
        (FamilyOperations.uniqueApplySymmApply (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β)))))
        (toFunInvFun_6 (equivPiSplitAtGt (Γ := fun β => ZMod (q' β)) α)
          (equivPiSplitAtGt (Γ := fun β => ZMod (Q β)) α))
    have hc := univIdentity_45 hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := univFilter_3 (q' α) (Q α) (hqQ α)
    have hc2Impl : ((w2Impl α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [w2Impl, f])
    exact expLePow (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) hc2Impl (by exact_mod_cast hw) inlInr
  have hcoordEach_2 : (0 : ℝ) < T ^ 4 := by positivity
  have hr : ∀ α, (q' α : ℝ) / q α + q' α / Q α ≤ 2 * (T ^ 4)⁻¹ := by
    intro α
    have h1 : (q' α : ℝ) / q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ hcoordEach_2]
      exact hq α
    have h2 : (q' α : ℝ) / Q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ hcoordEach_2]
      exact hQ α
    linarith
  calc _ ≤ ((Finset.univ.biUnion fun α => w1Impl α ∪ w2Impl α).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((w1Impl α).card + (w2Impl α).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun α _ => Finset.card_union_le _ _)
    _ ≤ ∑ α : σ, (2 * (T ^ 4)⁻¹ * N) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have := hr α
        nlinarith [hw1 α, hw2Impl α]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem actInProof_18 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ finiteIndexInProof : FamImpl w Γ} {y y' : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = finiteIndexInProof.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act finiteIndexInProof y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X modInProof

private theorem actInProof_17 {Γ Δ Θ carrierInProof : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype carrierInProof]
    {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → carrierInProof) (b : carrierInProof → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (distDistBound ρ φ ξ) (distDistBound ρ ψ y) δ := by
  have h' := eNNRealBound h (actAevalIff h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine actInProof_18 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [xIdentity]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [xIdentity]
    rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem injectiveGtZMod_6 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zMod_2 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zMod_2] at h'
  exact add_right_cancel h'

omit [DecidableEq σ] in
private theorem bijectiveGt {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : ∀ α, ZMod (Q α) => zMod_2 a d := by
  rw [← Finite.injective_iff_bijective]
  exact injectiveGtZMod_6 d

omit [DecidableEq σ] in
private theorem bijectiveGtZMod_5 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (zMod_2 p.1 d.1, zMod_2 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (injectiveGtZMod_6 d.1 h.1) (injectiveGtZMod_6 d.2 h.2)

theorem zModGtFamZMod (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q Q₀ Q' q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    [∀ α, NeZero (q' α)] {a : σ → ℕ → ℝ → ℝ≥0} (hLogLePow_11 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (a α)) (y : FamImpl w (∀ α, ZMod (q α))) {δ₁ S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) (hτ1 : 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ ≤ 1)
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α) (θ : ℝ≥0)
    (hJImpl : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) y δ₁) :
    Le zMod_2 (famZMod_2 θ Q' (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (famZMod_2 θ q' y)
      (δ₁ + Fintype.card σ * sc.T ^ (-10 : ℝ) +
        100 * Fintype.card σ * √sc.T * toFunToLex (2 * Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have h1 := actGt hJImpl (zModGt_10 (Q₀ := q) (Q := q'))
  have hj : SubmoduleCondition_3 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => zMod_2 p.2.1 p.2.2) :=
    cardEqFintypeCardCardSubtype_2 (toFunInvFunMap (Φ := Unit)) (zModGt_10 (Q₀ := Q₀) (Q := Q'))
  have hn : CondSuccCondition (distDistBound 1 Prod.fst (comapSubmodule _ hj (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (distDistBound 1 Prod.fst (comapSubmodule Prod.snd toFunInvFunMap
        (comapSubmodule _ (zModGt_10 (Q₀ := Q₀) (Q := Q')) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := univLeCard_15 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') coefficientNormInProof hq hQ
  have h2 := FamilyOperations.actInProof_5 (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zMod_2 p.1 d.1, zMod_2 p.2 d.2))
    bijectiveGtZMod_5 hj 1 hn (famGtCard_3 hT hσ hLogLePow_11 J₀ hS) (by positivity) hτ1
    (by convert hc using 4) h1
  have h3 := actInProof_17 h2 θ Prod.snd Prod.snd (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_6 e)
    (fun _ _ => rfl)
  have h4 := actInProof_17 h3 2 Prod.fst Prod.fst (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_6 e)
    (fun _ _ => rfl)
  have h5 := actInProof_17 h4 2 Prod.snd Prod.snd (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_6 e)
    (fun _ _ => rfl)
  have h6Impl := actUnivCard h5 2
  have h7 := pushInProof_4 (hMap_290 := zMod_2) (fun d => bijectiveGt d) (fun _ _ => rfl) h6Impl
  refine actInProof (actInProof_18 h7 (fun A => rfl) (fun X => rfl)) (le_of_eq ?_)
  ring

end ArtinLSeries.ProdSubtypeFstEquivSubtypeProdCardTheory
