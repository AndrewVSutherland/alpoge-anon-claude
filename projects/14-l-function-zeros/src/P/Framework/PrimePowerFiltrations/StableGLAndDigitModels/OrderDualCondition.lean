module

public import P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem inlIdentityEqZero {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : FpSpace p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem valueEqZero_1011 (φ : FpDual p) {x : FpSpace p} (hx : ∀ m, x (ι m) = 0) : finsuppLcomapDomain ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem valueEqZero_183 (φ : FpDual p) {n : ℕ} (h : n ∉ Set.range ι) : finsuppLcomapDomain ι φ (e p n) = 0 :=
  valueEqZero_1011 φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem zModEqZero_20 (h : Disjoint (Set.range ι) (Set.range ι')) (φ : FpDual p) (v : FpSpace p) :
    finsuppLcomapDomain ι φ (zMod_14 ι' v) = 0 :=
  valueEqZero_1011 φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem zModNeZero_5 {v : FpSpace p} (h : v ≠ 0) : zMod_14 ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem zModIdentity_152 {g : eventuallyFixingGL p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : FpSpace p) : g.1 (zMod_14 ι v) = zMod_14 ι v :=
  LinearMap.congr_fun (inlIdentityEqZero (f := g.1.toLinearMap ∘ₗ zMod_14 ι) (g := zMod_14 ι) fun n => by
    simp [zModIdentity_10, h]) v

def ZModRangeCondition (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : eventuallyFixingGL p →* eventuallyFixingGL p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (zMod_14 (t l) v) = zMod_14 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev OrderDualCondition (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem tendstoBound_2 {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) (s : Finset L) :
    ∃ δ : eventuallyFixingGL p →* eventuallyFixingGL p, ZModRangeCondition t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s hasImpl ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := zModIdentity_90 (p := p) (t a)
    have hAddStrictBound_2 : ∀ g v, (δ g).1 (zMod_14 (t a) v) = zMod_14 (t a) v := fun g =>
      zModIdentity_152 fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl hasImpl)) ⟨k, rfl⟩
    have hPowEqPowLePowOfLeOne : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (zMod_14 (t l) v) = zMod_14 (t l) v := fun g l hl =>
      zModIdentity_152 fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl hasImpl)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (inlIdentityEqZero fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← zModIdentity_10, hAddStrictBound_2, (hρ h).1, hAddStrictBound_2]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← zModIdentity_10, (hδ g).1 l hl, hPowEqPowLePowOfLeOne h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [hAddStrictBound_2, (hρ g).1]
      · rw [(hδ g).1 l hl, hPowEqPowLePowOfLeOne g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem ZModRangeCondition.toLinearMapOnePoint [Fintype L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {δ : eventuallyFixingGL p →* eventuallyFixingGL p}
    (h : ZModRangeCondition t Finset.univ δ)
    (g : eventuallyFixingGL p) (l : L) (φ : FpDual p) : toLinearMapOnePoint (δ g) (finsuppLcomapDomain (t l) φ) = finsuppLcomapDomain (t l) (toLinearMapOnePoint g φ) := by
  refine inlIdentityEqZero fun n => ?_
  show finsuppLcomapDomain (t l) φ ((δ g)⁻¹.1 (e p n)) = finsuppLcomapDomain (t l) (ArithmeticProofFramework.ResidueGeometry.toLinearMapOnePoint g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← zModIdentity_10, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [zModIdentity_18, zModIdentity_18]; rfl
    · rw [zModEqZero_20 (ht hl), zModEqZero_20 (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [valueEqZero_183 _ (hb l)]

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
