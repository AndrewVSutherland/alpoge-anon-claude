module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MaximalIdealIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory

def subgroupEquiv_14 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def subgroupEquivEquiv {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    subgroupEquiv_14 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (subgroupEquiv_14 T).subtype

theorem typeGt {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    zMemRange c T n τ (fun v k => e k v (z v (σ k))) = zMemRange c T n τ z := by
  have hn (v) : logLeFinrank (c v) (fun k => e k v (z v (σ k))) = logLeFinrank (c v) (z v) :=
    (funext fun _ => cardEquivEquivEq fun k => by rw [hc]).trans (cardEquivGt _ (z v) σ)
  by_cases h : ∀ v, logLeFinrank (c v) (z v) = τ v
  · rw [iteEqLeftEq c T fun v => (hn v).trans (h v), iteEqLeftEq c T h, tensorPower, tensorPower]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [valueEqZero_70 c T h, valueEqZero_70 c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

def equivPerm_30 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (MoveCarrier_2 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem equivPermEqInlLab (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : UniformDyadicSample I j)
    (v : MoveCarrier E) :
    equivPerm_30 g (inlLab s I E j r i ω v) = inlLab s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem equivPermIdentity_12 (g : Equiv.Perm (Fin (2 ^ j))) (z : MoveCarrier E → MoveCarrier_2 ρ κ I j) :
    tendstoGtElimDistinct s I E j (fun v => equivPerm_30 g (z v)) = tendstoGtElimDistinct s I E j z := by
  unfold tendstoGtElimDistinct
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := UniformDyadicSample I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← equivPermEqInlLab, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → MoveCarrier_2 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => equivPerm_30 (g k))

theorem moveMemSubgroupEquiv (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ subgroupEquiv_14 (moveCarrier s I E j n τ) := fun x =>
  typeGt σ (fun k _ => equivPerm_30 (g k)) (fun k => equivPermIdentity_12 (g k)) (fun _ _ _ => rfl) x

theorem zModIdentity_3 (b : Bool) {x x' : MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j}
    (hx : moveCarrier s I E j n τ x ≠ 0) (hx' : moveCarrier s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := evalIdentityIdentity_5 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := evalIdentityIdentity_5 hx'
  obtain ⟨σ, hσ⟩ := existsEquivPerm_2 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show equivPerm_30 (g k) (inlLab s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [equivPermEqInlLab, hg k]
  cases b <;> simp only [comapDistinct, evalIdentity_2, inlLab, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem iIdentity_3 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → UniformDyadicSample I j}
    (h : evalIdentity_2 s E r i ω (.inl false) = evalIdentity_2 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [evalIdentity_2, inlLab, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => UniformDyadicSample.injectiveCMFieldProperties (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem rIdentity {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → UniformDyadicSample I j}
    (h : evalIdentity_2 s E r i ω (.inl true) = evalIdentity_2 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [evalIdentity_2, inlLab, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => UniformDyadicSample.injectiveCMFieldProperties (h' k).2⟩

theorem valuePos_10 (j : ℕ) : 0 < derivMemW j := Real.sqrt_pos.2 (by positivity)

theorem inlInrIdentity_4 (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    inlInr_8 E j L = inlInr_23 (fun e : E => e * derivMemW j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem subgroupEquivGt (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hM0Impl : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : moveCarrier s I E j n τ ≠ 0) :
    EquivPermRangeChainData (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) (M * derivMemW j)
      (subgroupEquiv_14 (moveCarrier s I E j n τ)) (subgroupEquivEquiv _) := by
  have hw := (valuePos_10 j).le
  refine ⟨h, mul_nonneg hM0Impl hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := evalIdentityIdentity_5 hx
    obtain ⟨r', i', ω', -, rfl⟩ := evalIdentityIdentity_5 hx'
    obtain ⟨rfl, rfl⟩ := iIdentity_3 ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := evalIdentityIdentity_5 hx
    obtain ⟨r', i', ω', -, rfl⟩ := evalIdentityIdentity_5 hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (valuePos_10 j)
    funext k
    have h1 := congrFun he k
    simp only [evalIdentity_2, inlLab, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, UniformDyadicSample.labIdentity_7 (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := zModIdentity_3 b hx hx'
    exact ⟨⟨_, moveMemSubgroupEquiv σ g⟩, e⟩

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
