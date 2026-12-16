import P.DiophantineApplications.DirectionalValuations.PortSrc

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section NumberFieldFinitePlaceCondition_24
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem triImpl (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem normLeMax_3 (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using triImpl x y 0

def selImpl (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def rangeLeStar (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def cbImpl (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def comapEqValuation (Z : Set K) (r b : K) : K := if (Z ∩ rangeLeStar b r).Nonempty then selImpl (Z ∩ rangeLeStar b r) else selImpl (rangeLeStar b r)

theorem selMemS {S : Set K} (h : S.Nonempty) : selImpl S ∈ S := by
  unfold selImpl
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem selEqZero {S : Set K} (h : 0 ∈ S) : selImpl S = 0 := if_pos h

theorem triTransLtEq {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : rangeLeStar b r = rangeLeStar b' r := by
  ext x
  exact ⟨fun hx => (triImpl x b b').trans_lt (max_lt hx h),
    fun hx => (triImpl x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem triMaxLeEq {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : cbImpl b r = cbImpl b' r := by
  ext x
  exact ⟨fun hx => (triImpl x b b').trans (max_le hx h),
    fun hx => (triImpl x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem bMembership_7 {b r : K} (h : r ≠ 0) : b ∈ rangeLeStar b r := by simp [rangeLeStar, h]

theorem bMembership_9 (b r : K) : b ∈ cbImpl b r := by simp [cbImpl]

theorem reduceDIteMem (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : comapEqValuation Z r b ∈ rangeLeStar b r := by
  unfold comapEqValuation
  split_ifs with h0
  · exact (selMemS h0).2
  · exact selMemS ⟨b, bMembership_7 h⟩

theorem valuationLtOne_8 {c a : K} (h : subalgebraInProof c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((normLeMax_3 a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem subalgebraInProof_157 {c a r b x : K} (h : IntegralIdentityLogCondition c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ rangeLeStar b r) (hx : x ∈ rangeLeStar b r) :
    subalgebraInProof c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (triImpl x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← triTransLtEq hx]
    simpa [rangeLeStar] using hlt
  refine ⟨(normLeMax_3 x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (valuationLtOne_8 h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure TendstoFinsetSumCondition (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, subalgebraInProof c z ∨ z = 0
  idealMembership : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  factorialBound : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : TendstoFinsetSumCondition c)
def TendstoFinsetSumCondition.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ IntegralIdentityLogCondition c q.1 q.2 ∧ selImpl (Q.Z ∩ cbImpl q.1 q.2) = q.1}
def TendstoFinsetSumCondition.IdealSpanCardCondition (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem TendstoFinsetSumCondition.adjoinIntegralClosure : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ IntegralIdentityLogCondition c q.1 q.2 ∧ selImpl (Q.Z ∩ cbImpl q.1 q.2) = q.1}.Finite).to_subtype

theorem TendstoFinsetSumCondition.normIdentity_37 {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := selMemS (S := Q.Z ∩ cbImpl z r) ⟨z, hz, bMembership_9 z r⟩
  have hn : ‖z - selImpl (Q.Z ∩ cbImpl z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(selImpl (Q.Z ∩ cbImpl z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.idealMembership r hr).1, (Q.idealMembership r hr).2, move h hn⟩,
    by rw [← triMaxLeEq hn]⟩, rfl, hn⟩

theorem TendstoFinsetSumCondition.mvPolynomialEqZero_3 (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (selEqZero ⟨Q.zero, by simpa [cbImpl] using h⟩)

theorem TendstoFinsetSumCondition.idealInclusion {a r r' : K} (ha : a ∈ Q.Z) (h : Q.IdealSpanCardCondition r r') : Q.Z ∩ rangeLeStar a r' = Q.Z ∩ cbImpl a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem TendstoFinsetSumCondition.unfoldIdealInclusionEq (x : Q.V) {r' : K} (h : Q.IdealSpanCardCondition x.1.2 r') : comapEqValuation Q.Z r' x.1.1 = x.1.1 := by
  unfold comapEqValuation
  rw [Q.idealInclusion x.2.1 h, if_pos ⟨_, x.2.1, bMembership_9 _ _⟩, x.2.2.2.2]

theorem TendstoFinsetSumCondition.normLtSubalgebra (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖comapEqValuation Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (subalgebraInProof c (comapEqValuation Q.Z x.1.2 b) ∨ comapEqValuation Q.Z x.1.2 b = 0) := by
  have hm := reduceDIteMem Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ rangeLeStar b x.1.2).Nonempty
  · rw [comapEqValuation, if_pos h0]; exact Q.ok _ (selMemS h0).1
  · exact Or.inl (subalgebraInProof_157 x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem TendstoFinsetSumCondition.aevalEqZero_3 (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.IdealSpanCardCondition t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem TendstoFinsetSumCondition.finitePlaceEqFinrank (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.IdealSpanCardCondition g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem TendstoFinsetSumCondition.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.IdealSpanCardCondition x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨g0Impl, h0, hc⟩ := Q.factorialBound
  obtain ⟨g, hg, hn⟩ := Q.finitePlaceEqFinrank 1 ⟨g0Impl, h0, by simpa using (Q.idealMembership g0Impl h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.idealMembership g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra hNeInProof
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero hNeInProof
    exact hNeInProof (Q.mvPolynomialEqZero_3 y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.normIdentity_37 Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle g0Impl h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem TendstoFinsetSumCondition.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.IdealSpanCardCondition c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.IdealSpanCardCondition c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.aevalEqZero_3 c Q.factorialBound
  obtain ⟨x, e, hx⟩ := Q.normIdentity_37 Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.mvPolynomialEqZero_3 x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y y0Impl hy => Subtype.ext (Prod.ext (y0Impl.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end NumberFieldFinitePlaceCondition_24

theorem primrecSuccBound_3 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, logLeNatAbs (u g) = 0) (g h : F)
    (h0 : 0 < primrecSucc (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (primrecSucc (u g) ≠ 0 ∨ primrecSucc (u h) ≠ 0) := by
  have hNeInProof : u (g / h) ≠ 0 := fun e => by simp [e, primrecSucc] at h0
  have hg : u g ≠ 0 := fun e => hNeInProof (by simp [e])
  have hh : u h ≠ 0 := fun e => hNeInProof (by simp [e])
  have l1 := hu g
  have l2Impl := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at l2Impl h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 l2Impl h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, l2Impl] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
