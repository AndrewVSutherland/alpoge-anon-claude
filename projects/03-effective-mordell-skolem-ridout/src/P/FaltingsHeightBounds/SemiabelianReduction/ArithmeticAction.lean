import P.FaltingsHeightBounds.SemiabelianReduction.AbcAndLogarithmicRadicalBound

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open Function

namespace hconjInProof_2

variable {k : Type} [Field k]

lemma xIdentity_26 {s : Set (ValuationSubringIdealCondition_2 k)} {g : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k} (hg : g ∈ subgroupInProof_28 s) :
    g (existsArithmeticAbelianHeights k) = existsArithmeticAbelianHeights k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [subgroupInProof_28, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma aIdentity_187 {u : ValuationSubringIdealCondition_2 k} {g : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma tensorProductMemAdjoin {u : ValuationSubringIdealCondition_2 k} {g : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k} (hu : g u = u) {x : ValuationSubringIdealCondition_2 k}
    (hx : x ∈ abc_and_logarithmicRadicalBound u) : g x ∈ abc_and_logarithmicRadicalBound u := by
  let g' : ValuationSubringIdealCondition_2 k →ₐ[Algebra.adjoin k {u}] ValuationSubringIdealCondition_2 k :=
    { (g : ValuationSubringIdealCondition_2 k →+* ValuationSubringIdealCondition_2 k) with commutes' := fun a => aIdentity_187 hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma uIdentity_35 {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹) {g : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k}
    (ht : g (existsArithmeticAbelianHeights k) = existsArithmeticAbelianHeights k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma hunitAbcAndLogarithmicRadicalBound {u : ValuationSubringIdealCondition_2 k} (P : Ideal (abc_and_logarithmicRadicalBound u)) [P.IsMaximal]
    {O : ValuationSubring (ValuationSubringIdealCondition_2 k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : abc_and_logarithmicRadicalBound u, b ∉ P ∧ x * b = a) ∧
      ∀ x : abc_and_logarithmicRadicalBound u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k} (hg : ∀ x ∈ abc_and_logarithmicRadicalBound u, g x ∈ abc_and_logarithmicRadicalBound u)
    (hgPImpl : ∀ x : abc_and_logarithmicRadicalBound u, (⟨g x, hg x x.2⟩ : abc_and_logarithmicRadicalBound u) - x ∈ P) : ArithmeticActionToGrpCondition O g id := by
  have hunit : ∀ c : abc_and_logarithmicRadicalBound u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : abc_and_logarithmicRadicalBound u := ⟨g a, hg a a.2⟩ with hga
  set gb : abc_and_logarithmicRadicalBound u := ⟨g b, hg b b.2⟩ with hGcdDvdRightIdentity_3
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (hgPImpl b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (hgPImpl a)) (P.mul_mem_left _ (hgPImpl b))
  have hvImpl := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have hprodImpl : (g x - id x) * (gb * b : abc_and_logarithmicRadicalBound u).1 = (ga * b - a * gb : abc_and_logarithmicRadicalBound u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have hbbImpl : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← hprodImpl, map_mul, hunit _ hbbImpl, mul_one] at hvImpl
  exact hvImpl


variable {p : ℕ} {s : Set (ValuationSubringIdealCondition_2 k)}

abbrev detIdentity_2 (χ : subgroupInProof_28 s →* Multiplicative (ZMod p)) : IntermediateField k (ValuationSubringIdealCondition_2 k) :=
  IntermediateField.fixedField (χ.ker.map (subgroupInProof_28 s).subtype)

lemma xIdentity_106 {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {x : ValuationSubringIdealCondition_2 k} :
    x ∈ detIdentity_2 χ ↔ ∀ n : subgroupInProof_28 s, χ n = 1 → n.1 x = x := by
  simp only [detIdentity_2, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma xMemDetIdentity {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {x : ValuationSubringIdealCondition_2 k}
    (h : ∀ g : subgroupInProof_28 s, g.1 x = x) : x ∈ detIdentity_2 χ :=
  xIdentity_106.mpr fun n _ => h n

lemma algebraMapIdentity_575 (g : subgroupInProof_28 s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k) r) = algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k) r := by
  let φ : Polynomial k →ₐ[k] ValuationSubringIdealCondition_2 k := (IsScalarTower.toAlgHom k (RatFunc k) (ValuationSubringIdealCondition_2 k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (xIdentity_26 g.2).1
    simpa [φ, existsArithmeticAbelianHeights, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma isGaloisInProof [Fact p.Prime] [CharP k p] (χ : subgroupInProof_28 s →* Multiplicative (ZMod p)) :
    IsGalois (detIdentity_2 χ) (ValuationSubringIdealCondition_2 k) := by
  have : CharP (ValuationSubringIdealCondition_2 k) p := charP_of_injective_algebraMap (algebraMap k (ValuationSubringIdealCondition_2 k)).injective p
  have : CharP (detIdentity_2 χ) p := charP_of_injective_algebraMap (algebraMap k (detIdentity_2 χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have perfectFieldIsLocalRing : PerfectRing (detIdentity_2 χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ValuationSubringIdealCondition_2 k) hp
    have hyL : y ∈ detIdentity_2 χ := xIdentity_106.mpr fun n hn => by
      apply frobenius_inj (ValuationSubringIdealCondition_2 k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact xIdentity_106.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (detIdentity_2 χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (detIdentity_2 χ) (ValuationSubringIdealCondition_2 k) := by
    constructor
    intro x
    obtain ⟨f, rEqZero, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* detIdentity_2 χ := (algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k)).codRestrict (detIdentity_2 χ)
      (fun r => xMemDetIdentity fun g => algebraMapIdentity_575 g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr rEqZero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (detIdentity_2 χ) (ValuationSubringIdealCondition_2 k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} :
    (ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k) →* subgroupInProof_28 s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [subgroupInProof_28, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ detIdentity_2 χ := xMemDetIdentity fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (xIdentity_26 g.2).1
        · exact (xIdentity_26 g.2).2.1 x hx
      · exact (xIdentity_26 g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma existsSubgroup_7 [Fact p.Prime] [CharP k p] {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)}
    (hunr : CoeffEvalCondition_2 χ) (σ : ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k) :
    ∃ n : subgroupInProof_28 s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := isGaloisInProof χ
  obtain ⟨s', hHsInProof_14, hs'⟩ := hunr.1
  let N' : Subgroup (ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (detIdentity_2 χ) (IntermediateField.adjoin (detIdentity_2 χ) s') := by
    have : Finite s' := hHsInProof_14.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (detIdentity_2 χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ detIdentity_2 χ := xIdentity_106.mpr fun n hn => by
      let detIdentity_105 : ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => xIdentity_106.mp c.2 n hn)
      have e : toG detIdentity_105 = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : detIdentity_105 ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx detIdentity_105 this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def cjImpl (τ : subgroupInProof_28 s) (z : ValuationSubringIdealCondition_2 k) (a : ZMod p) : ValuationSubringIdealCondition_2 k := (τ ^ a.val : subgroupInProof_28 s).1 z

lemma arithmeticActionImpl [Fact p.Prime] {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {τ : subgroupInProof_28 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : ValuationSubringIdealCondition_2 k} (hz : z ∈ detIdentity_2 χ) (g : subgroupInProof_28 s) :
    g.1 z = cjImpl τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have hvImpl : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, hvImpl, inv_mul_cancel]
  have h1 := xIdentity_106.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma multiplicativeIdentity_8 [Fact p.Prime] {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {τ : subgroupInProof_28 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : ValuationSubringIdealCondition_2 k} (hz : z ∈ detIdentity_2 χ) (g : subgroupInProof_28 s)
    (a : ZMod p) : g.1 (cjImpl τ z a) = cjImpl τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := arithmeticActionImpl hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [cjImpl, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def mvPowerSeries_4 {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹) (τ : subgroupInProof_28 s) (a : ZMod p) :
    abc_and_logarithmicRadicalBound u →+* abc_and_logarithmicRadicalBound u where
  toFun x := ⟨cjImpl τ x.1 a, tensorProductMemAdjoin (uIdentity_35 hu (xIdentity_26 (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [cjImpl])
  map_mul' x y := Subtype.ext (by simp [cjImpl])
  map_zero' := Subtype.ext (by simp [cjImpl])
  map_add' x y := Subtype.ext (by simp [cjImpl])

def fderivIdentity (s : Set (ValuationSubringIdealCondition_2 k)) {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (abc_and_logarithmicRadicalBound u) where
  carrier := {x | ∀ g : subgroupInProof_28 s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := aIdentity_187 (uIdentity_35 hu (xIdentity_26 g.2).1) a

def idealFderivIdentity [Fact p.Prime] {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹)
    (χ : subgroupInProof_28 s →* Multiplicative (ZMod p))
    (τ : subgroupInProof_28 s) : Ideal (fderivIdentity s hu) where
  carrier := {r | ∃ z : abc_and_logarithmicRadicalBound u, z.1 ∈ detIdentity_2 χ ∧ ∑ b : ZMod p, mvPowerSeries_4 hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (xMemDetIdentity c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, mvPowerSeries_4 hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma outPrime_42 (hconj : PermEquivPermPhaseData) (hloc : IdealAbcAndLogarithmicRadicalBound) [Fact p.Prime] [CharP k p]
    {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹)
    (hunr : CoeffEvalCondition_2 χ) {τ : subgroupInProof_28 s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (abc_and_logarithmicRadicalBound u)) [P.IsMaximal]
    (hP : ∀ z : abc_and_logarithmicRadicalBound u, z.1 ∈ detIdentity_2 χ → ∑ b : ZMod p, mvPowerSeries_4 hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have hSubgroupAbcAndLogarithmic : ∀ g : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k, g ∈ subgroupInProof_28 s → ∀ x ∈ abc_and_logarithmicRadicalBound u,
      g x ∈ abc_and_logarithmicRadicalBound u := fun g hg x hx => tensorProductMemAdjoin (uIdentity_35 hu (xIdentity_26 hg).1) hx
  have h1P : (1 : abc_and_logarithmicRadicalBound u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : abc_and_logarithmicRadicalBound u, x.1 ∈ detIdentity_2 χ → mvPowerSeries_4 hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := isGaloisInProof (s := s) χ
    let ι : (abc_and_logarithmicRadicalBound u).toSubring →+* abc_and_logarithmicRadicalBound u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (abc_and_logarithmicRadicalBound u ⧸ P) := Ideal.Quotient.field P
    let e : (abc_and_logarithmicRadicalBound u).toSubring →+* abc_and_logarithmicRadicalBound u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (abc_and_logarithmicRadicalBound u).toSubring →+* abc_and_logarithmicRadicalBound u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((mvPowerSeries_4 hu τ a).comp ι)
    have hvar : existsArithmeticAbelianHeights k ∈ detIdentity_2 χ := xMemDetIdentity fun g => (xIdentity_26 g.2).1
    have hh : ∀ σ : ValuationSubringIdealCondition_2 k ≃ₐ[detIdentity_2 χ] ValuationSubringIdealCondition_2 k, ∀ x ∈ (abc_and_logarithmicRadicalBound u).toSubring,
        σ x ∈ (abc_and_logarithmicRadicalBound u).toSubring :=
      fun σ x hx => tensorProductMemAdjoin (g := σ.restrictScalars k) (uIdentity_35 hu (σ.commutes ⟨existsArithmeticAbelianHeights k, hvar⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (detIdentity_2 χ) (ValuationSubringIdealCondition_2 k) (abc_and_logarithmicRadicalBound u ⧸ P) (abc_and_logarithmicRadicalBound u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ detIdentity_2 χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, hCardIdentity_20⟩ := existsSubgroup_7 hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : subgroupInProof_28 s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have realInProof_79 := hSubgroupAbcAndLogarithmic ρ.1 ρ.2
    have hPowEqLeMulOfOneLeRight_2 : ∀ x : abc_and_logarithmicRadicalBound u, (⟨ρ.1 x, realInProof_79 x x.2⟩ : abc_and_logarithmicRadicalBound u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : subgroupInProof_28 s).1 x.1 ∈ abc_and_logarithmicRadicalBound u := hSubgroupAbcAndLogarithmic _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : mvPowerSeries_4 hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, realInProof_79 x x.2⟩ :=
        Subtype.ext (by simp only [mvPowerSeries_4, cjImpl, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : subgroupInProof_28 s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← hCardIdentity_20, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : mvPowerSeries_4 hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : subgroupInProof_28 s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := hunitAbcAndLogarithmicRadicalBound P hO (g := ρ.1) realInProof_79 hPowEqLeMulOfOneLeRight_2
    have mulMemToSubring : ∀ c : k, algebraMap k (ValuationSubringIdealCondition_2 k) c ∈ abc_and_logarithmicRadicalBound u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (ValuationSubringIdealCondition_2 k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, mulMemToSubring c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : abc_and_logarithmicRadicalBound u, x.1 ∈ detIdentity_2 χ ∧ (a ≠ 0 → mvPowerSeries_4 hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra hNeInProof
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact hNeInProof ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c hIsAlgebraicIdentity_8 hcP using fun a => hres (mvPowerSeries_4 hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : abc_and_logarithmicRadicalBound u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have hZMod_5 : ∀ a b : ZMod p, mvPowerSeries_4 hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((xIdentity_26 (τ ^ b.val).2).2.2 _ (hIsAlgebraicIdentity_8 a))
    have hAlgebraMapLeT : ∀ a, (c a).1 ∈ detIdentity_2 χ := fun a => xMemDetIdentity fun g => (xIdentity_26 g.2).2.2 _ (hIsAlgebraicIdentity_8 a)
    have hIntermediateFieldMembership : z.1 ∈ detIdentity_2 χ := by
      have hz1Impl : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (abc_and_logarithmicRadicalBound u).val (fun a => x a - c a) _
      rw [hz1Impl]
      exact prod_mem fun a _ => sub_mem (hxL a) (hAlgebraMapLeT a)
    have hsum := hP z hIntermediateFieldMembership
    have htermImpl : ∀ b ∈ Finset.univ.erase (0 : ZMod p), mvPowerSeries_4 hu τ b z ∈ P := by
      intro b hb
      have ht : mvPowerSeries_4 hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (mvPowerSeries_4 hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (mvPowerSeries_4 hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show mvPowerSeries_4 hu τ b (x a - c a) = _
            rw [RingHom.map_sub, hZMod_5])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (hcP b)
    have h0 : mvPowerSeries_4 hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : subgroupInProof_28 s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have hzPImpl : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ htermImpl)
      rwa [add_sub_cancel_right] at this
    rw [hz] at hzPImpl
    obtain ⟨a, ha, hAsIdealIffValuation⟩ := Ideal.IsPrime.prod_mem_iff.mp hzPImpl
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (hcP a) hAsIdealIffValuation
    rwa [sub_sub_sub_cancel_right] at this

lemma cardEqValue (hconj : PermEquivPermPhaseData) (hloc : IdealAbcAndLogarithmicRadicalBound) [Fact p.Prime] [CharP k p]
    {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹)
    (hunr : CoeffEvalCondition_2 χ) {τ : subgroupInProof_28 s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ abc_and_logarithmicRadicalBound u, z ∈ detIdentity_2 χ ∧ ∑ a : ZMod p, cjImpl τ z a = 1 := by
  by_contra hNeInProof
  have h1 : (1 : fderivIdentity s hu) ∉ idealFderivIdentity hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : abc_and_logarithmicRadicalBound u, z.1 ∈ detIdentity_2 χ ∧
        ∑ b : ZMod p, mvPowerSeries_4 hu τ b z = (1 : fderivIdentity s hu).1 := h
    refine hNeInProof ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [mvPowerSeries_4] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (fderivIdentity s hu) (abc_and_logarithmicRadicalBound u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (fderivIdentity s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, hSubringGtMvPolynomial⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : abc_and_logarithmicRadicalBound u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine outPrime_42 hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : subgroupInProof_28 s,
      g.1 (∑ b : ZMod p, mvPowerSeries_4 hu τ b z).1 = (∑ b : ZMod p, mvPowerSeries_4 hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, mvPowerSeries_4 hu τ b z).1 = ∑ b : ZMod p, cjImpl τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [multiplicativeIdentity_8 hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, mvPowerSeries_4 hu τ b z, hr⟩ : fderivIdentity s hu) ∈ idealFderivIdentity hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← hSubringGtMvPolynomial] at this
  exact this

lemma rangeEqIdeal (hconj : PermEquivPermPhaseData) (hloc : IdealAbcAndLogarithmicRadicalBound) [Fact p.Prime] [CharP k p]
    {χ : subgroupInProof_28 s →* Multiplicative (ZMod p)} {u : ValuationSubringIdealCondition_2 k} (hu : u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹)
    (hunr : CoeffEvalCondition_2 χ) :
    ∃ y ∈ abc_and_logarithmicRadicalBound u, ∀ σ : subgroupInProof_28 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (ValuationSubringIdealCondition_2 k) p := charP_of_injective_algebraMap (algebraMap k (ValuationSubringIdealCondition_2 k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases htrivImpl : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [htrivImpl σ]⟩
  simp only [not_forall] at htrivImpl
  obtain ⟨g0Impl, hg0⟩ := htrivImpl
  have ha : Multiplicative.toAdd (χ g0Impl) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨g0Impl ^ (Multiplicative.toAdd (χ g0Impl))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ g0Impl))⁻¹.val • Multiplicative.toAdd (χ g0Impl)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, hCoeffMemS, hIntermediateFieldMembership, hT⟩ := cardEqValue hconj hloc hu hunr hτ
  let c : ZMod p →+* ValuationSubringIdealCondition_2 k := ZMod.castHom dvd_rfl (ValuationSubringIdealCondition_2 k)
  refine ⟨-∑ a : ZMod p, c a * cjImpl τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact tensorProductMemAdjoin (uIdentity_35 hu (xIdentity_26 (τ ^ a.val).2).1) hCoeffMemS
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, multiplicativeIdentity_8 hτ hIntermediateFieldMembership]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have hreImpl : ∑ a : ZMod p, c a * cjImpl τ z (j + a) = ∑ b : ZMod p, c (b - j) * cjImpl τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [hreImpl, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end hconjInProof_2

theorem hconjInProof_2 : ArithmeticAbelianHeightsCondition_115 := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact hconjInProof_2.rangeEqIdeal hconj hloc hu hunr

end Arithmetic.AbelianHeights.Semiabelian
