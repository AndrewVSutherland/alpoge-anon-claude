import P.DiophantineApplications.TwoAdicResidueFields.TacticOfNat
import P.DiophantineApplications.TwoAdicResidueFields.SeventhPowerLevelAndCompletion

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [ValuationTacticClass K t]
local notation "ι" => algebraMap K F

def sumIffAeval : subringInProof_32 K t := ⟨t, oneBound_82⟩
variable {K t} in
def addSubgroupLam (g : subringInProof_32 K t) : Prop := ∃ c : K, (g : F) = ι c

structure KillingFormToSubmoduleCondition where
  V : Type
  root : V
  κ : V → Type
  detIdentity_2 : ∀ x, Field (κ x)
  G : ∀ x, submoduleCompletion (κ x)
  ρ : ∀ x, subringInProof_32 K t →+* κ x
  ker : ∀ g : subringInProof_32 K t, isUnitIffEval K t g < 1 ↔ ∀ x, ρ x g = 0
  hOneStrictBound : ∀ g : subringInProof_32 K t, addSubgroupLam g → ∀ x, ρ x g = 0 → isUnitIffEval K t g < 1
  algebraMapMemO : ∀ x z, z ∈ (G x).C ↔ ∃ g, addSubgroupLam g ∧ z = ρ x g
  submoduleMembership_4 : ∀ x, ρ x (sumIffAeval K t) ∉ (G x).C
  Adj : subringInProof_32 K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (sumIffAeval K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] KillingFormToSubmoduleCondition.detIdentity_2

variable {K t}
theorem addSubgroupLam.add {f g : subringInProof_32 K t} (a : addSubgroupLam f) (b : addSubgroupLam g) : addSubgroupLam (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem addSubgroupLam.intermediateFieldGt {f g : subringInProof_32 K t} (a : addSubgroupLam f) (b : addSubgroupLam g) : addSubgroupLam (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem addSubgroupLam.mul {f g : subringInProof_32 K t} (a : addSubgroupLam f) (b : addSubgroupLam g) : addSubgroupLam (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem addSubgroupLam.pow {f : subringInProof_32 K t} (a : addSubgroupLam f) (n : ℕ) : addSubgroupLam (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem addSubgroupLam.ackMembership : addSubgroupLam (1 : subringInProof_32 K t) := ⟨1, by simp⟩

namespace KillingFormToSubmoduleCondition
variable (R : KillingFormToSubmoduleCondition K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (sumIffAeval K t)
def ValuationCondition (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, addSubgroupLam g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem comapIdentity {g : subringInProof_32 K t} (a : addSubgroupLam g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.algebraMapMemO x _).2 ⟨g, a, rfl⟩
theorem cardBound {g : subringInProof_32 K t} (a : addSubgroupLam g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.hOneStrictBound g a x h) x'
theorem ValuationCondition.distBound_5 {g : subringInProof_32 K t} (a : addSubgroupLam g) : R.ValuationCondition 0 fun x => R.ρ x g :=
  ⟨fun x => submoduleCompletion.H.comapIdentity (comapIdentity a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem ValuationCondition.congr (a : R.ValuationCondition k y) (h : ∀ x, z x = y x) : R.ValuationCondition k z := by rwa [funext h]
theorem ValuationCondition.add (a : R.ValuationCondition k y) (b : R.ValuationCondition k z) : R.ValuationCondition k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem ValuationCondition.mul (a : R.ValuationCondition j y) (b : R.ValuationCondition k z) : R.ValuationCondition (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (comapIdentity hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (comapIdentity hg' f.1))
  have c3Impl := mul_lt_one_of_lt_of_le (a f hf) c2
  have ofNatCond := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at c3Impl ofNatCond
  convert Valuation.map_add_lt _ c3Impl ofNatCond using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem ValuationCondition.pow (a : R.ValuationCondition j y) (n : ℕ) : R.ValuationCondition (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (ValuationCondition.distBound_5 addSubgroupLam.ackMembership).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem ValuationCondition.up (o : R.ValuationCondition 1 fun _ => 1) (a : R.ValuationCondition j y) (h : j ≤ k) : R.ValuationCondition k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem ValuationCondition.add' (o : R.ValuationCondition 1 fun _ => 1) (a : R.ValuationCondition j y) (b : R.ValuationCondition k z) :
    R.ValuationCondition (max j k) fun x => y x + z x := (ValuationCondition.up o a (le_max_left _ _)).add (ValuationCondition.up o b (le_max_right _ _))
theorem coeffEqF {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (submoduleCompletion.mvPolynomialIdentity hc h0 d)
theorem valuationBound_3 {κ : Type} [Field κ] (G : submoduleCompletion κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.xEqY_15 h)
theorem linearIndependentIdentity {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.ValuationCondition k y ∧ R.ValuationCondition k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, addSubgroupLam g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.algebraMapMemO _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine coeffEqF (sub_mem (mul_mem b (comapIdentity hg _)) (comapIdentity hg' _)) (d := f.2) ?_
      have c3Impl := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at c3Impl
      convert Valuation.map_sub_lt _ (a2 f hf) c3Impl using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [cardBound hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have k1Impl := key ⟨x, d⟩ (by simp)
    have k2Impl := key ⟨x', d'⟩ (by simp)
    simp only at k1Impl k2Impl
    have k3 := cardBound (((ha.pow (2 ^ n)).mul hg).intermediateFieldGt hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, k1Impl]) x'
    rw [map_sub, map_mul, map_pow] at k3
    exact valuationBound_3 (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination k2Impl - k3))
variable (o : R.ValuationCondition 1 fun _ => 1) (addBoundMinpolyIdentity : R.ValuationCondition 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o addBoundMinpolyIdentity hc
theorem existsLeTotalMulOne (m n : ℕ) (a : R.ValuationCondition j fun x => c x ^ 2 ^ m) (b : R.ValuationCondition k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, addSubgroupLam g ∧ ∀ x, c x = R.ρ x g := linearIndependentIdentity hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using addBoundMinpolyIdentity.pow k, b, by simp [max_eq_right h]⟩
theorem existsLtOrGeValuation (m n : ℕ) (hy : R.ValuationCondition j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.ValuationCondition j fun x => c x ^ 2 ^ m * y x) (b : R.ValuationCondition k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, addSubgroupLam g ∧ ∀ x, c x = R.ρ x g := linearIndependentIdentity hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add addBoundMinpolyIdentity).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end KillingFormToSubmoduleCondition

macro "valuationLtOne" o:term : tactic => `(tactic| ((apply KillingFormToSubmoduleCondition.ValuationCondition.up $o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' $o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : subringInProof_32 K t) : (Φ.S x).finsuppStrictBound g ≤ 1 := valuationIff_46.1 g.2 _ (Φ.algebraicIndependentIdentity x)
omit [ValuationTacticClass K t] in
theorem Frame.signIdentity (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).finsuppStrictBound (t - ι c) := by
  have := (Φ.algebraicIndependentIdentity x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.linearIndependentIff (x : Φ.V) : (Φ.S x).finsuppStrictBound t = 1 := le_antisymm (Φ.le x (sumIffAeval K t)) (by simpa using Φ.signIdentity x 0)
theorem Frame.matrixEqOne_4 (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).finsuppStrictBound m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.linearIndependentIff x
def Frame.polynomialIdentity (o : Φ.ValuationCondition 1 fun _ => 1) : KillingFormToSubmoduleCondition K t where
  V := Φ.V
  root := Φ.root
  κ x := ZetaCarrier (Φ.S x)
  detIdentity_2 _ := inferInstance
  G x := tosubmoduleCompletion (Φ.levelSeven x)
  ρ x := { toFun g := submoduleInProof_2 (Φ.S x) g
           map_one' := submoduleEqW
           map_mul' a b := submoduleIdentity_6 (Φ.le x a) (Φ.le x b)
           map_zero' := submoduleEqZero_8 (by simp)
           map_add' a b := submoduleIdentity_15 (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => submoduleEqZero_8 (valuationIff_32.1 h _ (Φ.algebraicIndependentIdentity x)), fun h => valuationIff_32.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.gEqInl w hw
    exact hx.lt_one_iff_lt_one.1 ((submoduleEqZero (Φ.le x g)).1 (h x))⟩
  hOneStrictBound := by
    rintro g ⟨c, hc⟩ x h
    have := (submoduleEqZero (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [ofRealEqComapIdentity]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.algebraicIndependentIdentity x).1 1 c).2 (by simpa using b))
  algebraMapMemO x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (ofRealEqComapIdentity c).le.trans (by simpa using ((Φ.algebraicIndependentIdentity x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  submoduleMembership_4 x := fun ⟨c, h, e⟩ => (Φ.signIdentity x c).not_gt ((submoduleIffToR (Φ.linearIndependentIff x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show morGt f.2 (submoduleInProof_2 _ m) = max 1 (morGt f.2 (submoduleInProof_2 _ t))
    refine (morGtIdentity_2 (S := Φ.S f.1) f.2 (Φ.matrixEqOne_4 f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (morGtIdentity_2 (S := Φ.S f.1) f.2 (Φ.linearIndependentIff f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨sumIffAeval K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.ValuationCondition.le {k : ℕ} {Y : Φ.V → F} (a : Φ.ValuationCondition k Y) (x : Φ.V) : (Φ.S x).finsuppStrictBound (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using lamLeB (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.linearIndependentIff] using lamLeB (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.signIdentity x c).not_gt hc).elim
theorem Frame.ValuationCondition.polynomialIdentity (o : Φ.ValuationCondition 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.ValuationCondition k Y) :
    (Φ.polynomialIdentity o).ValuationCondition k fun x => submoduleInProof_2 (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((morGtBound_2 (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (morGtIdentity_2 (S := Φ.S x) d (Φ.linearIndependentIff x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).finsuppStrictBound (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.matrixEqOne_4 x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).finsuppStrictBound (ι c) ≤ 1 := by
      have b := (lamLeB (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).finsuppStrictBound (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : subringInProof_32 K t := ⟨ι c, (ofRealEqComapIdentity c).le.trans (by simpa using ((Φ.algebraicIndependentIdentity e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.matrixEqOne_4 f.1 h.2.1
    have m1 : (Φ.polynomialIdentity o).ρ f.1 m ≠ 0 := fun z => ((submoduleEqZero (Φ.le f.1 m)).1 z).ne (Φ.matrixEqOne_4 f.1 h.2.1)
    have e0 : submoduleInProof_2 (Φ.S f.1) ((m : F) ^ k) = submoduleInProof_2 (Φ.S f.1) m ^ k := map_pow ((Φ.polynomialIdentity o).ρ f.1) m k
    have e1 : submoduleInProof_2 (Φ.S f.1) (Y f.1) / submoduleInProof_2 (Φ.S f.1) m ^ k - submoduleInProof_2 (Φ.S f.1) (ι c) =
        submoduleInProof_2 (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have prodEqMul : submoduleInProof_2 (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).finsuppStrictBound (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).finsuppStrictBound ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [submoduleIdentity_22 (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ prodEqMul), ← e0, ← submoduleIdentity_6 (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (morGt (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (morGtBound_2 (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end Arithmetic.TwoAdicEighthPowers
