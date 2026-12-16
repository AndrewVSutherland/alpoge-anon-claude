import P.DiophantineApplications.DirectionalValuations.SrcEdge

noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Arithmetic.FourTermSeventhPowers
open Classical


namespace CyclicRatioAtlas

def basePoint : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' basePoint

theorem monotoneProj : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [basePoint, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def setoidPadicAlgCl (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def QuotientCarrier_2 (p : ℕ) [Fact p.Prime] : Type := Quotient (setoidPadicAlgCl p)

def rep {p : ℕ} [Fact p.Prime] (q : QuotientCarrier_2 p) : PadicAlgCl p := (Quotient.out q).1

theorem repEqOne_2 {p : ℕ} [Fact p.Prime] (q : QuotientCarrier_2 p) : ‖rep q‖ = 1 := (Quotient.out q).2

def ackMembership (p : ℕ) [Fact p.Prime] : QuotientCarrier_2 p := Quotient.mk _ ⟨1, norm_one⟩

structure ConstVarSaturationData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  detLaw : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def massOnePoint {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def mvPolynomialPadicAlgCl_4 (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def mvPolynomialPadicAlgCl_5 {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def GermPadicAlgClCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ IsHomogeneousSubalgebraCondition p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, logLeNatAbs (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure LiftCondition_17 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)) (etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3))
    (HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ) : Prop where
  normLeN : MaxCondition_5 p l
  flow : PairSpaceCondition D
  factorialBound : 1 < ‖α‖
  triImpl : ConstVarSaturationData D α X Y Z
  padicAlgCl_19 : ConstVarSaturationData D α Z X Y
  residueIdentityEqPow : zp = Z / X
  algebraMapPadicAlgCl_3 : etaleCoordinates_18.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_4 : SubElimCondition (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_6 : etaleCoordinates_19.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Y / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_2 : SubElimCondition zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_9 : ∀ q, (HdImpl q).tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α)
  hAlgebraMapEqPadicAlgCl : ∀ q, SubElimCondition (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  matrixIdentity_579 : GermPadicAlgClCondition etaleCoordinates_18 true (w none)
  padicAlgCl_15 : GermPadicAlgClCondition etaleCoordinates_19 false (w (some none))
  padicAlgCl_16 : ∀ q, GermPadicAlgClCondition (HdImpl q) true (w (some (some q)))

def finsuppStrictBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (ackMembership p)))).map proj monotoneProj

def quotientCarrier_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)) (etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3))
    (HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (QuotientCarrier_2 p)) → F → F
  | none => etaleCoordinates_18.δ 0
  | some none => etaleCoordinates_19.δ 0
  | some (some q) => (HdImpl q).δ 0

def finSumFinEquivInProof {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (QuotientCarrier_2 p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def padicAlgCl_3 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (QuotientCarrier_2 p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def etaleCoordinates_17 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, EtaleCoordinates l D (finSumFinEquivInProof v i) (padicAlgCl_3 α i)
  | (j, none) => etaleCoordinates_18 j
  | (j, some q) => HdImpl j q

structure FamImpl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  normLeN : MaxCondition_5 p l
  flow : PairSpaceCondition D
  factorialBound : 1 < ‖α‖
  triImpl : ∀ j, ConstVarSaturationData D α (v j) (v (j + 1)) (v (j + 2))
  algebraMapPadicAlgCl_3 : ∀ j, (etaleCoordinates_18 j).tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_4 : ∀ j, SubElimCondition (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_9 : ∀ j q, (HdImpl j q).tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  hAlgebraMapEqPadicAlgCl : ∀ j q, SubElimCondition (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def quotientCarrier {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (QuotientCarrier_2 p)) → (Fin 3 × Option (QuotientCarrier_2 p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem powNeZero_38 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hPowDistinct_5 : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have hPowBound_80 : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul hPowDistinct_5 hPowBound_80, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem algebraMapNeZero_28 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, powNeZero_38 α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem powEqZero_28 {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (hprodImpl : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, hprodImpl, sub_self, zero_div]

open Polynomial in
theorem existsIntermediateFieldAdjoin {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hprodImpl : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := powEqZero_28 _ a b c hsum hprodImpl
    simpa [hg] using this
  · intro hs r hr
    apply algebraMapNeZero_28 α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem finrankIdentity_118 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hprodImpl : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, oneLeExpExp⟩ := existsIntermediateFieldAdjoin α a b c hsum hprodImpl
  have ha : a ≠ 0 := by rintro rfl; simp at hprodImpl
  have hb : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (oneLeExpExp hs)
  have hminImpl := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination hprodImpl)
    rw [hc']; field_simp
  have hAlgebraMapLeT : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact hAlgebraMapLeT
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← hminImpl, hd]

theorem isAlgebraicInProof_120 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hprodImpl : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := existsIntermediateFieldAdjoin α a b c hsum hprodImpl
  have ha0 : a ≠ 0 := by rintro rfl; simp at hprodImpl
  have hb0Impl : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ hb0Impl] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination hprodImpl)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem mulIdentity_1360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (hprodImpl : a * b * c = 1) (uniformPointsSucc : D a = a * (c - b)) (dbImpl : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hprodImpl
  have hb : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have h := congrArg D hprodImpl
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, uniformPointsSucc, dbImpl] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem transcendentalPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (hprodImpl : a * b * c = 1)
    (uniformPointsSucc : D a = a * (c - b)) (dbImpl : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : ConstVarSaturationData D α a b c :=
  have transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := isAlgebraicInProof_120 α a b c hsum hprodImpl hs
    exact halg h1 h2 h3
  { sum := hsum, prod := hprodImpl, dX := uniformPointsSucc, detLaw := dbImpl, gen := hgen, free := transcendentalAlgebraMap_9,
    deg := finrankIdentity_118 α a b c hsum hprodImpl transcendentalAlgebraMap_9 hgen }

open Polynomial in
theorem xNeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : NumberFieldSmoothCurveCondition_2 D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have hdegImpl : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at hdegImpl
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem algebraMapPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : NumberFieldSmoothCurveCondition_2 D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, ConstVarSaturationData D α (massOnePoint x y j) (massOnePoint x y (j + 1)) (massOnePoint x y (j + 2)) := by
  obtain ⟨hx, hy, hDy⟩ := xNeAlgebraMap hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have hprodImpl : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, hDy, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have detLaw : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have derivationInProof_3 := mulIdentity_1360 D _ _ _ hprodImpl dX detLaw
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have aevalEqZero_8 : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set subalgebraInProof_4 := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have isAlgebraicInProof_148 : y ∈ subalgebraInProof_4 := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hZImpl : x ^ 2 / y ∈ subalgebraInProof_4 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ subalgebraInProof_4 := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem isAlgebraicInProof_148 hZImpl
    have hNeInProof : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ subalgebraInProof_4 := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff hNeInProof]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem isAlgebraicInProof_148 2) isAlgebraicInProof_148)
        (sub_mem hx2 (mul_mem (subalgebraInProof_4.algebraMap_mem α) isAlgebraicInProof_148))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact isAlgebraicInProof_148
  have evalEqZero_30 : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set E1Impl := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ E1Impl := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hm2Impl : -y / x ∈ E1Impl := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ E1Impl := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem hm2Impl hm1
    have hNeInProof : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ E1Impl := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff hNeInProof, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 hm2Impl)
        (sub_mem (pow_mem hm2Impl 2) (mul_mem (E1Impl.algebraMap_mem α) hm2Impl))
    have isAlgebraicInProof_148 : y ∈ E1Impl := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem hm2Impl) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact isAlgebraicInProof_148
  have aevalIdentity_36 : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hm2Impl : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem hm2Impl)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have hNeInProof : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have isAlgebraicInProof_148 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff hNeInProof]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact isAlgebraicInProof_148
  have t0 : ConstVarSaturationData D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    transcendentalPadicAlgCl D α _ _ _ hsum hprodImpl dX detLaw aevalEqZero_8 fun _ h _ => hY h
  have t1 : ConstVarSaturationData D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    transcendentalPadicAlgCl D α _ _ _ (by linear_combination hsum) (by linear_combination hprodImpl)
      detLaw derivationInProof_3 evalEqZero_30 fun h _ _ => hY h
  have t2 : ConstVarSaturationData D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    transcendentalPadicAlgCl D α _ _ _ (by linear_combination hsum) (by linear_combination hprodImpl)
      derivationInProof_3 dX aevalIdentity_36 fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def subringPadicAlgCl_7 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mvPolynomialLeOne_23 {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (subringPadicAlgCl_7 p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (subringPadicAlgCl_7 p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem coeffEqMvPolynomial_24 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem algebraMapNeZero_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) (hα : 1 < ‖α‖) :
    CharZeroMvPolynomialCondition_2 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (mvPolynomialPadicAlgCl_4 p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → CharZeroMvPolynomialCondition_2 (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have transcendentalAlgebraMap_9 := ht.free
  have hdegImpl := ht.deg
  rw [hsY] at hgen transcendentalAlgebraMap_9 hdegImpl
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have key2Impl : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, transcendentalAlgebraMap_9, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (subringPadicAlgCl_7 p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        mvPolynomialPadicAlgCl_4 p := by
      simp [mvPolynomialPadicAlgCl_4]
    rw [← h]
    exact mvPolynomialLeOne_23 _ m
  · show ‖MvPolynomial.constantCoeff (mvPolynomialPadicAlgCl_4 p)‖ < 1
    simp [mvPolynomialPadicAlgCl_4]
  · rw [coeffEqMvPolynomial_24]
    simp [mvPolynomialPadicAlgCl_4]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, key2Impl]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [hdegImpl]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have hAlgebraMapEqPowerSeries : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have h1a : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := transcendentalAlgebraMap_9.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (subringPadicAlgCl_7 p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, h1a⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a := by
        simp [mvPolynomialPadicAlgCl_5]
      rw [← h]
      exact mvPolynomialLeOne_23 _ m
    · have h : MvPolynomial.constantCoeff (mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [mvPolynomialPadicAlgCl_5]
      show ‖MvPolynomial.constantCoeff (mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1a)).trans_lt hca
    · rw [coeffEqMvPolynomial_24]
      simp [mvPolynomialPadicAlgCl_5]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ hAlgebraMapEqPowerSeries
      simp only [mvPolynomialPadicAlgCl_5, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * key2Impl -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, hdegImpl]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ hAlgebraMapEqPowerSeries, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero hAlgebraMapEqPowerSeries) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [mvPolynomialPadicAlgCl_5, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.detLaw, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have e3Impl : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have e4 : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -e3Impl + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at e4
      exact hA e4.symm
    have hZImpl : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination e4
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [hZImpl]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at hdegImpl
    norm_num at hdegImpl

theorem multiplicativeIdentity_29 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem oneStrictBound_74 {γ : Γ} (hl : logLeNatAbs γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [multiplicativeIdentity_29 γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (logLeNatAbs γ, -primrecSucc γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem oneBound_366 {γ : Γ} (ho : primrecSucc γ = 0) (hl : logLeNatAbs γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [multiplicativeIdentity_29 γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem algebraMapBound_38 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => oneStrictBound_74 ?_,
    fun ht => oneBound_366 (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem algebraMapIdentity_489 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.detLaw] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem etaleCoordinatesAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3), H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α) → H.EtaleCoordinatesCondition_4) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α) → H.EtaleCoordinatesCondition_4 := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have hAlgebraMapNeMapNeZero_14 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := algebraMapIdentity_489 ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((algebraMapBound_38 H.tosubmoduleInProof_22 a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have hAlgebraMapEqPowerSeries : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := algebraMapBound_38 H.tosubmoduleInProof_22 b ρ
    have hDistStrictBound : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [hDistStrictBound, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.algebraicIndependentIdentity b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem aLtNorm_2 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hAlgebraMapNeZero : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have hl1Impl : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hAlgebraMapNeZero (max_lt hA one_pos)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hn0Impl)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem primrecSuccEqAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have hAlgebraMapNeMapNeZero_3 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ hAlgebraMapNeMapNeZero_3
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) +
        primrecSucc (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ hAdjoinRootIdentity hMapZeroDistinct
    have hCardIdentity_9 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) hAdjoinRootIdentity
    have hNormEqLtOfLeOfLt_6 : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) hAdjoinRootIdentity
    have algebraMapInProof_146 : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hCardIdentity_9
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : IntegralIdentityLogCondition c 0 σ := ⟨Or.inr rfl, algebraMapInProof_146, hMapZeroDistinct, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact hCardIdentity_9⟩
      have h1 := hr σ hadm (by simpa using hNormEqLtOfLeOfLt_6)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hSpaceMvPolynomial : 0 < ‖σ‖ := norm_pos_iff.mpr algebraMapInProof_146
      have hdivImpl : c / (c / σ) = σ := by field_simp
      have hadm : IntegralIdentityLogCondition c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc algebraMapInProof_146, ?_, ?_⟩
        · rw [norm_div, div_lt_one hSpaceMvPolynomial]; exact hCardIdentity_9
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hSpaceMvPolynomial]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [hdivImpl] using hNormEqLtOfLeOfLt_6)
      rw [H.norm] at h1
      simpa [hdivImpl] using h1
  obtain ⟨σ1, h1a, h1b⟩ := aLtNorm_2 (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, h2aImpl, h2b⟩ := aLtNorm_2 (p := p) ‖σ1‖ h1b
  have k1Impl := key σ1 h1a h1b
  have k2Impl := key σ2 (lt_trans h1a h2aImpl) h2b
  have hNormEqLtOfLeOfLt_3 : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) h1a
  have differentiableOnEqExp : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log hNormEqLtOfLeOfLt_3 h2aImpl
  have ho : (primrecSucc (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (primrecSucc (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at k1Impl
  linarith

theorem projEqMultiplicative (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, basePoint, logLeNatAbs, WithZero.unzero_coe]

theorem primrecSuccEqZero_44 (γ : Γ) : primrecSucc (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [primrecSucc]
  · rw [projEqMultiplicative γ h]
    simp [primrecSucc, WithZero.unzero_coe]

theorem quotientCarrierValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    finsuppStrictBound w (p : F) < 1 ∧ (∀ g, primrecSucc (finsuppStrictBound w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, finsuppStrictBound w g = finsuppStrictBound w (algebraMap (PadicAlgCl p) F c)) ∧
    IsHomogeneousSubalgebraCondition p (finsuppStrictBound w) ((HdImpl (ackMembership p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), primrecSucc (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have hG1Impl := h.padicAlgCl_16 (ackMembership p)
  have hw0 : ∀ g, finsuppStrictBound w g = proj (w (some (some (ackMembership p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → primrecSucc (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      logLeNatAbs (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact primrecSuccEqAlgebraMap _ _ _ h.matrixIdentity_579.1 t ht
    · exact primrecSuccEqAlgebraMap _ _ _ h.padicAlgCl_15.1 t ht
    · exact primrecSuccEqAlgebraMap _ _ _ (h.padicAlgCl_16 q).1 t ht
  have hValuationIff : ∀ g g', g ≠ 0 → g' ≠ 0 → logLeNatAbs (w (some (some (ackMembership p))) g) =
      logLeNatAbs (w (some (some (ackMembership p))) g') →
      finsuppStrictBound w g = finsuppStrictBound w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, projEqMultiplicative _ ((Valuation.ne_zero_iff _).mpr hg),
      projEqMultiplicative _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => primrecSuccEqZero_44 _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hpF : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (ackMembership p))) _ hp0).2
    have hNeInProof : w (some (some (ackMembership p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [hpF, hw0, projEqMultiplicative _ hNeInProof,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, ht1Impl, ht2Impl⟩ := hG1Impl.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have ht0Impl : t = 0 := ht2Impl.mpr hg
      simp [hg, ht0Impl]
    · have ht0Impl : t ≠ 0 := fun h0 => hg (ht2Impl.mp h0)
      apply hValuationIff _ _ hg ((map_ne_zero _).mpr ht0Impl)
      rw [ht1Impl, (hconst (some (some (ackMembership p))) t ht0Impl).2]
  · have hA := hG1Impl.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (ackMembership p))) _)
          ≤ proj (w (some (some (ackMembership p))) (p : F) *
            max (w (some (some (ackMembership p))) g) (w (some (some (ackMembership p))) g')) :=
            monotoneProj (hA.add g g')
        _ = _ := by rw [map_mul, monotoneProj.map_max]
    · simp only [hw0]
      calc proj (w (some (some (ackMembership p))) _)
          ≤ proj (w (some (some (ackMembership p))) (p : F) *
            (w (some (some (ackMembership p))) g * w (some (some (ackMembership p))) g')) :=
            monotoneProj (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (ackMembership p))) _)
          ≤ proj (w (some (some (ackMembership p))) (p : F) * w (some (some (ackMembership p))) (p : F)) :=
            monotoneProj hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, primrecSucc]
    · exact (hconst d t ht).1


theorem multiplicativeIdentity_19 (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem multiplicativeEqR_2 (r : ℝ) (k : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_26 (r : ℝ) (k : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [primrecSucc]

theorem mulEqAdd_132 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR_2]

theorem primrecSuccIdentity_93 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, primrecSuccIdentity_26]
  ring

theorem withZeroCoeInvEq (γ : Γ) : logLeNatAbs γ⁻¹ = -logLeNatAbs γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [logLeNatAbs]
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, multiplicativeEqR_2]

theorem powEqMul_80 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact multiplicativeEqR_2 0 0
  | succ n ih =>
    rw [pow_succ, mulEqAdd_132 _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem iffHkWithZero (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ < δ ↔ logLeNatAbs γ < logLeNatAbs δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [primrecSuccIdentity_26] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [multiplicativeEqR_2, multiplicativeEqR_2, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem hkEq (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0)
    (h : logLeNatAbs γ = logLeNatAbs δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [primrecSuccIdentity_26] at h1 h2
  rw [multiplicativeEqR_2, multiplicativeEqR_2] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem projIdentity_16 (γ : Γ) : logLeNatAbs (proj γ) = logLeNatAbs γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [logLeNatAbs]
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  simp [proj, basePoint, logLeNatAbs]

theorem primrecSuccEqZero_50 (γ : Γ) : primrecSucc (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [primrecSucc]
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  simp [proj, basePoint, primrecSucc]

theorem valueEqZero_1358 : logLeNatAbs (1 : Γ) = 0 := multiplicativeEqR_2 0 0

theorem primrecSuccEqZero_116 : primrecSucc (1 : Γ) = 0 := by
  exact primrecSuccIdentity_26 0 0

theorem oneStrictBound_131 (γ : Γ) (hγ : γ ≠ 0) (h : logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  rw [multiplicativeEqR_2, primrecSuccIdentity_26] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem aIdentity_192 (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem primrecSuccIdentity_146 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, IntegralIdentityLogCondition c 0 (ρ n))
    (hend : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, logLeNatAbs (H.v 0 (ρ n) g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := hend n
    have hNeInProof : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNeInProof))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), hend n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, hend n]

theorem subEqMax_3 {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : logLeNatAbs (v y) ≠ logLeNatAbs (v u)) :
    logLeNatAbs (v (y - u)) = max (logLeNatAbs (v y)) (logLeNatAbs (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (iffHkWithZero _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (iffHkWithZero _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem algebraMapEqLog_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, primrecSucc (v n g) = 0)
    (hk : ∀ n t, logLeNatAbs (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (hk1Impl : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, logLeNatAbs (v n y) = k * (L / (n + 1)))
    (hNeInProof : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, logLeNatAbs (v n g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1))) :
    ∀ t, logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (hNeInProof t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using hNeInProof 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact aIdentity_192 _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      logLeNatAbs (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [subEqMax_3 (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have htposImpl : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff htposImpl).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hNLeAdd : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases hk1Impl with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt htposImpl)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases hk1Impl with rfl | rfl
    · refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff htposImpl.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hNLeAdd : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases hk1Impl with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem oneStrictBound_132 {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, primrecSucc (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, logLeNatAbs (v n g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (iffHkWithZero _ _ h0 one_ne_zero (hr n g) primrecSuccEqZero_116).mp (hlt n)
    rwa [valueEqZero_1358] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply oneStrictBound_131 _ hw
  rcases lt_trichotomy (logLeNatAbs (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < primrecSucc (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(primrecSucc (w g) : ℝ) * L| / logLeNatAbs (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have hMaxEqMaxLe : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(primrecSucc (w g) : ℝ) * L| < logLeNatAbs (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(primrecSucc (w g) : ℝ) * L| ≤ (primrecSucc (w g) : ℝ) * L := neg_abs_le _
    have h4 : (primrecSucc (w g) : ℝ) * (L / (n + 1)) = (primrecSucc (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (primrecSucc (w g) : ℝ) * L / (n + 1) * (n + 1) = (primrecSucc (w g) : ℝ) * L := by field_simp
    nlinarith

theorem linearCombinationLeTransEq {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (hValueNonneg_21 : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have hSubEqMapSubLe : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have hv0Impl : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hValueNonneg_21
  have hsmImpl : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl hSubEqMapSubLe
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr hv0Impl)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v hsmImpl]

theorem logIdentity_225 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ : PadicAlgCl p) (h : IntegralIdentityLogCondition c 0 ρ) : logLeNatAbs (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.algebraicIndependentIdentity 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem logIdentity_237 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hk : ∀ t, logLeNatAbs (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (hPowEqPolynomial_2 : logLeNatAbs (v zp) = Real.log ‖ρ‖) (algebraMapInProof_148 : ‖ρ‖ < 1)
    (kInProof : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (hValueNonneg_21 : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    logLeNatAbs (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
  have hLogEqLogNeg : Real.log ‖ρ‖ < 0 := Real.log_neg hDominantModulusEqLtOfLeOfNe algebraMapInProof_148
  have hZpDistinct : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hPowEqPolynomial_2
    have : logLeNatAbs (0 : Γ) = 0 := by simp [logLeNatAbs]
    linarith
  have hValuationEqOne_3 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr hZpDistinct
  have hOneNeZeroIdentity_4 : v zp < 1 := (iffHkWithZero _ _ hValuationEqOne_3 one_ne_zero (hr _)
      primrecSuccEqZero_116).mpr
    (by rw [hPowEqPolynomial_2, valueEqZero_1358]; exact hLogEqLogNeg)
  have hAddEqMapOneAddOfLt : v (1 + zp) = 1 := v.map_one_add_of_lt hOneNeZeroIdentity_4
  have hAckMembershipIdentity_3 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have oneLeExpExp := linearCombinationLeTransEq v η' _ hη hValueNonneg_21 heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have hLogIdentity_68 : logLeNatAbs (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [oneLeExpExp, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, hAddEqMapOneAddOfLt, one_pow, mul_one,
      div_eq_mul_inv, mulEqAdd_132 _ _ hvc (inv_ne_zero hValuationEqOne_3), withZeroCoeInvEq, hk,
          hPowEqPolynomial_2]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, hAddEqMapOneAddOfLt, hAckMembershipIdentity_3, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have hValuationDistinct_36 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr hValueNonneg_21
  have hsum := congrArg logLeNatAbs hs'
  rw [mulEqAdd_132 _ _ hvs hValuationDistinct_36, valueEqZero_1358, hLogIdentity_68] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, hAddEqMapOneAddOfLt, hAckMembershipIdentity_3, mul_one, mul_one] at this
  rw [this]; exact hOneNeZeroIdentity_4

theorem algebraMapEqLog_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, logLeNatAbs (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, logLeNatAbs (v n g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1))) :
    ∀ t, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [logLeNatAbs]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact aIdentity_192 (logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)))
    (primrecSucc (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem logIdentity_234 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, logLeNatAbs (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (hNeInProof : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (hValueNonneg_21 : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    logLeNatAbs (w η) = Real.log ‖c‖ := by
  have oneLeExpExp := linearCombinationLeTransEq w η _ hη hValueNonneg_21 heq
  have hs0 : s ≠ 0 := by simpa using hNeInProof 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have hAddDistinct_25 : 1 + s ≠ 0 := by rw [h1s]; exact hNeInProof _
  have hls : logLeNatAbs (w s) = 0 := by simpa using hS 0
  have hAddIdentity_198 : logLeNatAbs (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have hAddNeValuation : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr hAddDistinct_25
  rw [oneLeExpExp, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    mulEqAdd_132 _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ hAddNeValuation),
    mulEqAdd_132 _ _ hvc (inv_ne_zero hws), withZeroCoeInvEq,
    powEqMul_80 _ hAddNeValuation, hC, hls, hAddIdentity_198]
  ring

theorem maxIdentity_153 {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem algebraMapIdentity_441 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem algebraMapIdentity_398 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem valueEqZero_1252 : logLeNatAbs (1 : Γ) = 0 :=
  show logLeNatAbs ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    multiplicativeEqR_2 0 0

theorem primrecSuccEqZero_69 : primrecSucc (1 : Γ) = 0 := by
  have h := primrecSuccIdentity_26 0 0
  rw [neg_zero] at h
  exact h

theorem oneBound_421 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (x : F) (h : logLeNatAbs (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (iffHkWithZero 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    primrecSuccEqZero_69 (hr x)).mp hc
  rw [valueEqZero_1252] at h'
  linarith

theorem oneStrictBound_48 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (x : F) (h : logLeNatAbs (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (iffHkWithZero (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    primrecSuccEqZero_69).mpr (by rw [valueEqZero_1252]; exact h)

theorem valuationNeZeroIffEq_6 {F : Type} [Field F] (inlEqZero inrEqOne : Valuation F Γ)
    (hr1 : ∀ g, primrecSucc (inlEqZero g) = 0) (hr2Impl : ∀ g, primrecSucc (inrEqOne g) = 0) (x : F)
    (h : logLeNatAbs (inlEqZero x) = logLeNatAbs (inrEqOne x)) : inlEqZero x = inrEqOne x := by
  by_cases hx : x = 0
  · simp [hx]
  exact hkEq _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (hr2Impl x) h

theorem polynomialIdentity_126 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (inlEqZero inrEqOne : Valuation F Γ)
    (hk : ∀ t, inlEqZero (algebraMap (PadicAlgCl p) F t) = inrEqOne (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, inlEqZero (s - algebraMap (PadicAlgCl p) F t) = inrEqOne (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : inlEqZero (Polynomial.aeval s P) = inrEqOne (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem intermediateFieldMemAdjoinSimpleEq {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (inlEqZero inrEqOne : Valuation F Γ)
    (hk : ∀ t, inlEqZero (algebraMap (PadicAlgCl p) F t) = inrEqOne (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, inlEqZero (s - algebraMap (PadicAlgCl p) F t) = inrEqOne (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : inlEqZero g = inrEqOne g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, polynomialIdentity_126 s inlEqZero inrEqOne hk hs r,
    polynomialIdentity_126 s inlEqZero inrEqOne hk hs q]

def padicAlgCl_20 {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * padicAlgCl_20 a n ^ 2 - padicAlgCl_20 a n ^ 3

theorem sMembership_57 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : padicAlgCl_20 a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem powBoundInProof_971 (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem powBoundInProof_1000 {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem prodBound_45 {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (powBoundInProof_1000 ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem mvPolynomialBound_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (prodBound_45 ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem mvPolynomialMemS_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem powBoundInProof_1753 {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (oneLeExpExp : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (padicAlgCl_20 a n) ≤ ω η ∧ ω (η - padicAlgCl_20 a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact powBoundInProof_971 _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (powBoundInProof_971 _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -oneLeExpExp
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [padicAlgCl_20, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := padicAlgCl_20 a n with he
    have hitImpl : padicAlgCl_20 a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [hitImpl]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination oneLeExpExp
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have lamInProof_91 : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have hSqrtEqSqrtNonneg : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (powBoundInProof_971 _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (hSqrtEqSqrtNonneg η le_rfl) lamInProof_91) (hSqrtEqSqrtNonneg e ih1)

theorem powStrictBound_52 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (x z : F) (hx : logLeNatAbs (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have hzzImpl : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr hzzImpl
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (logLeNatAbs (ω z) / logLeNatAbs (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, iffHkWithZero _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    hzzImpl (hr _) (hr _), ω.map_pow, powEqMul_80 _ hxz]
  have hNBound_4 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : logLeNatAbs (ω z) / logLeNatAbs (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem algebraMapBound_37 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (hk : ∀ t, logLeNatAbs (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, logLeNatAbs (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : logLeNatAbs (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact transcendentalAlgebraMap_9 (isAlgebraic_zero)
  have heightLeFinrank : logLeNatAbs (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := hkEq _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) primrecSuccEqZero_69 (by rw [heightLeFinrank, valueEqZero_1252])
  have hk1Impl : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    oneBound_421 ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, hk1Impl, ?_, (oneStrictBound_48 ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact hk1Impl c hc.le

theorem mvPolynomialLePow_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) s)
    (oneLeExpExp : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (hk : ∀ t, logLeNatAbs (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, logLeNatAbs (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : logLeNatAbs (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        padicAlgCl_20 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, hk1Impl, hcs, hη⟩ := algebraMapBound_37 hc transcendentalAlgebraMap_9 ω hr hk hs he
  obtain ⟨hPowEqHmono, hPowBound_178⟩ := powBoundInProof_1753 ω _ η oneLeExpExp hη N
  apply mvPolynomialBound_33 ω hk1Impl M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hPowEqHmono.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using hPowBound_178

theorem algebraMapPadicAlgClEq_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) s)
    (oneLeExpExp : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (padicAlgCl_22 : SubElimCondition s c η) (inlEqZero inrEqOne : Valuation F Γ)
    (hr1 : ∀ g, primrecSucc (inlEqZero g) = 0) (hk1Impl : ∀ t, logLeNatAbs (inlEqZero (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, logLeNatAbs (inlEqZero (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : logLeNatAbs (inlEqZero η) < 0)
    (hr2Impl : ∀ g, primrecSucc (inrEqOne g) = 0) (hk2Impl : ∀ t, logLeNatAbs (inrEqOne (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs2Impl : ∀ t, logLeNatAbs (inrEqOne (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he2Impl : logLeNatAbs (inrEqOne η) < 0) :
    ∀ g, inlEqZero g = inrEqOne g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, inlEqZero (algebraMap (PadicAlgCl p) F t) = inrEqOne (algebraMap (PadicAlgCl p) F t) :=
    fun t => valuationNeZeroIffEq_6 inlEqZero inrEqOne hr1 hr2Impl _ (by rw [hk1Impl, hk2Impl])
  have hs : ∀ t, inlEqZero (s - algebraMap (PadicAlgCl p) F t) = inrEqOne (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => valuationNeZeroIffEq_6 inlEqZero inrEqOne hr1 hr2Impl _ (by rw [hs1, hs2Impl])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := padicAlgCl_22 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => transcendentalAlgebraMap_9 ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => transcendentalAlgebraMap_9 ⟨Q, hQ, h⟩
  have hNeInProof : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact hNeInProof hAB
  have hordle : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact hNeInProof hAB
  have hgeqImpl : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have hSMembership_2 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have hAlgebraMapIdentity_161 : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) hSMembership_2
  have hIsRatBound : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem hAlgebraMapIdentity_161 (pow_mem (add_mem (one_mem _) hSMembership_2) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → inlEqZero (MvPolynomial.aeval x M) = inrEqOne (MvPolynomial.aeval x M) := by
    intro M hM hAevalEqZero
    obtain ⟨submoduleMatrix, hN1⟩ := powStrictBound_52 inlEqZero hr1 η _ he1 hAevalEqZero
    obtain ⟨N2, hN2⟩ := powStrictBound_52 inrEqOne hr2Impl η _ he2Impl hAevalEqZero
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      padicAlgCl_20 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max submoduleMatrix N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply mvPolynomialMemS_3
      intro i
      fin_cases i
      · simpa [hy] using hSMembership_2
      · simpa [hy] using hAlgebraMapIdentity_161
      · simpa [hy] using sMembership_57 _ _ hIsRatBound (max submoduleMatrix N2)
    have c1 := mvPolynomialLePow_15 hc transcendentalAlgebraMap_9 oneLeExpExp inlEqZero hr1 hk1Impl hs1 he1 M hM (max submoduleMatrix N2)
    have c2 := mvPolynomialLePow_15 hc transcendentalAlgebraMap_9 oneLeExpExp inrEqOne hr2Impl hk2Impl hs2Impl he2Impl M hM (max submoduleMatrix N2)
    have e1 : inlEqZero (MvPolynomial.aeval y M) = inlEqZero (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact inlEqZero.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : inrEqOne (MvPolynomial.aeval y M) = inrEqOne (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact inrEqOne.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact intermediateFieldMemAdjoinSimpleEq s inlEqZero inrEqOne hk hs _ hyS
  rw [hgeqImpl, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB hordle, polynomialIdentity_126 s inlEqZero inrEqOne hk hs P,
    polynomialIdentity_126 s inlEqZero inrEqOne hk hs Q]

theorem quotientCarrierValuation_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    ∀ d g, logLeNatAbs (w d g) = logLeNatAbs (finsuppStrictBound w g) := by
  intro d g
  have hB := algebraMapNeZero_34 h.triImpl h.factorialBound
  have hBLtP := algebraMapNeZero_34 h.padicAlgCl_19 h.factorialBound
  have hα0 : α ≠ 0 := by rintro rfl; have := h.factorialBound; rw [norm_zero] at this; linarith
  have hClosedBallMembership : X ≠ 0 := by intro h0; have := h.triImpl.prod; rw [h0] at this; simp at this
  have hY0Impl : Y ≠ 0 := by intro h0; have := h.triImpl.prod; rw [h0] at this; simp at this
  have hZ0 : Z ≠ 0 := by intro h0; have := h.triImpl.prod; rw [h0] at this; simp at this
  have hAlgebraMapNeMapNeZero_14 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.factorialBound
  have hEPos : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg hEPos he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have hRingHomIdentity_6 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have hValueNeZero : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have primrecSuccPolynomial : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [hRingHomIdentity_6 n]; exact he1)
  have hNormEqPadicAlgCl : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← hRingHomIdentity_6 n]; exact pow_le_of_le_one (norm_nonneg _) (primrecSuccPolynomial n).le (Nat.succ_ne_zero n)
  have hLogIdentity_322 : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (hRingHomIdentity_6 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hEPos he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have hPowIdentity_621 : ∀ n, IntegralIdentityLogCondition (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, hValueNeZero n, primrecSuccPolynomial n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (hNormEqPadicAlgCl n)⟩
  have hPadicAlgClIdentity_3 : ∀ n, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, hValueNeZero n, primrecSuccPolynomial n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (hValueNeZero n)⟩
  have hPowIdentity_410 : ∀ n, IntegralIdentityLogCondition (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (hValueNeZero n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hValueNeZero n))]; exact lt_of_lt_of_le hc3 (hNormEqPadicAlgCl n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (hValueNeZero n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [primrecSuccPolynomial n]
  have gAImpl := primrecSuccIdentity_146 etaleCoordinates_18 true (w none) h.matrixIdentity_579.1 π _ hL hPowIdentity_621
    (fun n => by simpa using hLogIdentity_322 n)
  have explicitBounds_11 := fun q => primrecSuccIdentity_146 (HdImpl q) true (w (some (some q))) (h.padicAlgCl_16 q).1 π _ hL
    hPadicAlgClIdentity_3 (fun n => by simpa using hLogIdentity_322 n)
  have constInProof_2 := primrecSuccIdentity_146 etaleCoordinates_19 false (w (some none)) h.padicAlgCl_15.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL hPowIdentity_410 (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact hLogIdentity_322 n)
  have transcendentalAlgebraMap_9 := hB.1.free
  have hNeInProof : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply transcendentalAlgebraMap_9; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have hValueNonneg_21 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hZ0 hAlgebraMapNeMapNeZero_14
  have oneLeExpExp : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, logLeNatAbs (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, logLeNatAbs (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨algebraMapEqLog_9 (fun n => etaleCoordinates_18.v 0 (π n)) _ _ hL (fun n t => etaleCoordinates_18.norm 0 (π n)
        t) gAImpl,
        algebraMapEqLog_6 (fun n => etaleCoordinates_18.v 0 (π n)) _ _ hL (fun n g => etaleCoordinates_18.real 0 (π n) g)
          (fun n t => etaleCoordinates_18.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (logIdentity_225 etaleCoordinates_18.tosubmoduleInProof_22 (π n) (hPowIdentity_621 n)).trans
                         (hLogIdentity_322 n))
          hNeInProof gAImpl, ?_⟩
      obtain ⟨N, hN⟩ := gAImpl _ hValueNonneg_21
      exact oneStrictBound_132 (fun n => etaleCoordinates_18.v 0 (π n)) _ _ hL (fun n g => etaleCoordinates_18.real 0 (π n) g) _
        hValueNonneg_21 N hN (fun n => h.algebraMapPadicAlgCl_3.small 0 (π n) (hPowIdentity_621 n))
    · have hbasisInr := hBLtP.1.root
      simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hbasisInr
      rw [← h.residueIdentityEqPow, ← map_pow] at hbasisInr
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hY0Impl hAlgebraMapNeMapNeZero_14
      have hsum := h.triImpl.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.residueIdentityEqPow]; exact algebraMapIdentity_441 X Y Z α hClosedBallMembership hY0Impl hAlgebraMapNeMapNeZero_14 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.residueIdentityEqPow]; exact algebraMapIdentity_398 X Y Z α hClosedBallMembership hAlgebraMapNeMapNeZero_14 hsum
      have hinImpl := fun n : ℕ => logIdentity_237 (etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) (etaleCoordinates_19.real 0 _)
        (etaleCoordinates_19.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (logIdentity_225 etaleCoordinates_19.tosubmoduleInProof_22 _ (hPowIdentity_410 n)) (hPowIdentity_410 n).2.2.1 (hPowIdentity_410 n).2.1 hc0
        (h.algebraMapPadicAlgCl_6.small 0 _ (hPowIdentity_410 n)) hY' hbasisInr hs hζ
      have hy : ∀ n : ℕ, logLeNatAbs (etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(hinImpl n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (hValueNeZero
            n)),
          hLogIdentity_322]
        ring
      refine ⟨algebraMapEqLog_9 (fun n => etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => etaleCoordinates_19.norm 0 _ t) constInProof_2,
        algebraMapEqLog_6 (fun n => etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => etaleCoordinates_19.real 0 _
            g)
          (fun n t => etaleCoordinates_19.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy hNeInProof constInProof_2, ?_⟩
      obtain ⟨N, hN⟩ := constInProof_2 _ hValueNonneg_21
      exact oneStrictBound_132 (fun n => etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => etaleCoordinates_19.real
          0 _ g) _
        hValueNonneg_21 N hN (fun n => (hinImpl n).2)
    · have hy : ∀ n : ℕ, logLeNatAbs ((HdImpl q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (logIdentity_225 (HdImpl q).tosubmoduleInProof_22 (π n) (hPadicAlgClIdentity_3 n)).trans (hLogIdentity_322 n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact hNeInProof _
      have hS := algebraMapEqLog_6 (fun n => (HdImpl q).v 0 (π n)) _ _ hL
        (fun n g => (HdImpl q).real 0 (π n) g) (fun n t => (HdImpl q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (explicitBounds_11 q)
      refine ⟨algebraMapEqLog_9 (fun n => (HdImpl q).v 0 (π n)) _ _ hL (fun n t => (HdImpl q).norm 0 (π
          n) t)
        (explicitBounds_11 q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, maxIdentity_153 _ _ (repEqOne_2 q)]
      · obtain ⟨N, hN⟩ := explicitBounds_11 q _ hValueNonneg_21
        exact oneStrictBound_132 (fun n => (HdImpl q).v 0 (π n)) _ _ hL (fun n g => (HdImpl q).real 0 (π
            n) g) _
          hValueNonneg_21 N hN (fun n => (h.algebraMapPadicAlgCl_9 q).small 0 (π n) (hPadicAlgClIdentity_3 n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, primrecSucc ((w d).map proj monotoneProj g) = 0) ∧
      (∀ t, logLeNatAbs ((w d).map proj monotoneProj (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, logLeNatAbs ((w d).map proj monotoneProj (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      logLeNatAbs ((w d).map proj monotoneProj (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact primrecSuccEqZero_50 _,
      fun t => by rw [Valuation.map_apply, projIdentity_16]; exact hC t,
      fun t => by rw [Valuation.map_apply, projIdentity_16]; exact hS t, ?_⟩
    rw [Valuation.map_apply, projIdentity_16,
      logIdentity_234 (w d) _ _ _ hc0 hC hS hNeInProof hE hValueNonneg_21 oneLeExpExp]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, a4Impl⟩ := nice d
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := nice (some (some (ackMembership p)))
  have e := congrArg logLeNatAbs (algebraMapPadicAlgClEq_2 hc transcendentalAlgebraMap_9 oneLeExpExp h.algebraMapPadicAlgCl_4 _ _ a1 a2 a3 a4Impl b1Impl b2Impl b3Impl b4Impl g)
  rw [Valuation.map_apply, Valuation.map_apply, projIdentity_16, projIdentity_16] at e
  rw [show finsuppStrictBound w g = proj (w (some (some (ackMembership p))) g) from rfl, projIdentity_16]
  exact e

def multiplicativeOfAdd_6 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem rIdentity_24 (r : ℝ) : logLeNatAbs (multiplicativeOfAdd_6 r) = r := by
  simp [logLeNatAbs, multiplicativeOfAdd_6]

theorem valueNeZero_671 (r : ℝ) : multiplicativeOfAdd_6 r ≠ 0 := WithZero.coe_ne_zero

theorem aIdentity_137 {a : Γ} (ha : a ≠ 0) (h : primrecSucc a = 0) :
    a = multiplicativeOfAdd_6 (logLeNatAbs a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [primrecSucc, logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold multiplicativeOfAdd_6
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem iffUnfoldWithZero_11 {r s : ℝ} : multiplicativeOfAdd_6 r ≤ multiplicativeOfAdd_6 s ↔ r ≤ s := by
  unfold multiplicativeOfAdd_6
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem iffLtIffNotGe_3 {r s : ℝ} : multiplicativeOfAdd_6 r < multiplicativeOfAdd_6 s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, iffUnfoldWithZero_11]

theorem oneIdentity_225 : multiplicativeOfAdd_6 0 = 1 := rfl

theorem projIdentity_20 {a : Γ} (ha : a ≠ 0) : proj a = multiplicativeOfAdd_6 (logLeNatAbs a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, basePoint, logLeNatAbs, multiplicativeOfAdd_6]

theorem projIdentity_28 (a : Γ) : logLeNatAbs (proj a) = logLeNatAbs a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [projIdentity_20 ha, rIdentity_24]

theorem primrecSuccEqZero_23 (a : Γ) : primrecSucc (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [primrecSucc]
  · rw [projIdentity_20 ha]; simp [primrecSucc, multiplicativeOfAdd_6]

theorem normDistinct_6 (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hn0Impl)]; exact_mod_cast hn0Impl)
  have hLeTransIdentity_4 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hLeTransIdentity_4]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow hn0Impl] at hLeTransIdentity_4
    exact hpn hLeTransIdentity_4.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem padicAlgCl_12 {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem algebraMapEqLog_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = multiplicativeOfAdd_6 (Real.log ‖t‖) := by
  rw [← hlg t]
  exact aIdentity_137 ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (subgroupZMod_3 _)

theorem algebraMapBound_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [algebraMapEqLog_5 subgroupZMod_3 hlg hs, algebraMapEqLog_5 subgroupZMod_3 hlg ht, iffUnfoldWithZero_11]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem bBound_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ → logLeNatAbs (H.v 0 ρ g) ≤ B) : logLeNatAbs (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (primrecSucc (W g) : ℝ)
  set ε : ℝ := (logLeNatAbs (W g) - B) / (|k| + 1) with hPowIdentity_24
  have hk1Impl : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hk1Impl
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hρr⟩ := normDistinct_6 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := padicAlgCl_12 kInProof algebraMapInProof_148
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 kInProof) algebraMapInProof_148
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 kInProof)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < logLeNatAbs (W g) - B := by
    rw [hPowIdentity_24, mul_div_assoc', div_lt_iff₀ hk1Impl]
    nlinarith [abs_nonneg k]
  linarith

theorem bBound_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ logLeNatAbs (H.v 0 ρ g)) :
    B ≤ logLeNatAbs (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (primrecSucc (W g) : ℝ)
  set ε : ℝ := (B - logLeNatAbs (W g)) / (|k - N| + 1) with hPowIdentity_24
  have hk1Impl : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hk1Impl
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hρr⟩ := normDistinct_6 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := padicAlgCl_12 kInProof algebraMapInProof_148
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 kInProof) algebraMapInProof_148
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 kInProof)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - logLeNatAbs (W g) := by
    rw [hPowIdentity_24, mul_div_assoc', div_lt_iff₀ hk1Impl]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem algebraMapEqLog_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, primrecSucc (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    logLeNatAbs (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [logLeNatAbs]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hρr⟩ := normDistinct_6 p r hr1
  have he := hr ρ (padicAlgCl_12 kInProof algebraMapInProof_148) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem polynomialEqLog_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    logLeNatAbs (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have hNeInProof : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have hzvImpl : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.algebraicIndependentIdentity 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have hLamBound_4 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq hLamBound_4] at h1
    exact h1
  apply le_antisymm
  · apply bBound_33 hG hNeInProof
    intro ρ hρ
    have subgroupZMod_3 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have hPowerSeriesBound : H.v 0 ρ z ≤ 1 := by
      rw [hzvImpl ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact algebraMapBound_28 subgroupZMod_3 hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' hPowerSeriesBound n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact algebraMapBound_28 subgroupZMod_3 hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hNeInProof) (subgroupZMod_3 _),
      algebraMapEqLog_5 subgroupZMod_3 hlg hc1, iffUnfoldWithZero_11] at hle
    exact hle
  · apply bBound_24 hG hNeInProof n1
    intro ρ hρ
    have subgroupZMod_3 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have kInProof : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 kInProof
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.algebraicIndependentIdentity 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have hcoefImpl : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, hcoefImpl]
      exact mul_ne_zero hc1 (pow_ne_zero _ kInProof)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [hcoefImpl] at hle
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hNeInProof) (subgroupZMod_3 (Polynomial.aeval z P)),
      algebraMapEqLog_5 subgroupZMod_3 hlg (mul_ne_zero hc1 (pow_ne_zero _ kInProof)),
      iffUnfoldWithZero_11] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 kInProof)), Real.log_pow] at hle
    exact hle

theorem logBound_522 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    logLeNatAbs (W η) ≤ Real.log ‖c‖ := by
  apply bBound_33 hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [algebraMapEqLog_5 (H.real 0 ρ) (H.norm 0 ρ) hc,
    aIdentity_137 ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    iffUnfoldWithZero_11] at h1
  exact h1

theorem monotoneProjMapMax {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : IsHomogeneousSubalgebraCondition p u δ) (h : ∀ g, proj (u g) = w' g) : IsHomogeneousSubalgebraCondition p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← monotoneProj.map_max, ← map_mul]
    exact monotoneProj (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact monotoneProj (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact monotoneProj hu.prime

theorem oneBound_287 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (hgzImpl : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = multiplicativeOfAdd_6 (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ detLog z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact algebraMapBound_28 subgroupZMod_3 hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have heImpl : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have hunitInProof_5 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have hMulNonneg_3 : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have h00Impl : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [h00Impl, MvPolynomial.aeval_zero]
    rfl
  have hmem0 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, hMulNonneg_3]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have hByIdentity_242 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← hunitInProof_5]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, hmem0⟩
    rw [hgzImpl B' n1 hn1 hmax, ← oneIdentity_225, iffUnfoldWithZero_11]
    apply Real.log_nonneg
    have := hmax 0 hmem0
    rw [hMulNonneg_3, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, heImpl]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have hFrontierEqSphere : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have hinImpl : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' hFrontierEqSphere le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact hinImpl)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le hByIdentity_242)]
    exact hByIdentity_242
  have hBDistinct : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro h0Impl
    rw [h0Impl, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ hBDistinct]
    _ ≤ 1 := hA1


theorem quotientCarrierValuation_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) (hU : OverValuationCondition_4) :
    ∀ d, ∃ φ : F, ∀ g, finsuppStrictBound w (quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d g - (HdImpl (ackMembership p)).δ 0 g - φ * D g) ≤
      finsuppStrictBound w (p : F) * finsuppStrictBound w g := by
  intro d
  have hBt := algebraMapNeZero_34 h.triImpl h.factorialBound
  have hEt := hBt.2.1 (rep (ackMembership p)) (repEqOne_2 _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have mDifferentiableAt := quotientCarrierValuation h
  have hE := quotientCarrierValuation_3 h
  have hG := (h.padicAlgCl_16 (ackMembership p)).1
  have hPolynomialGtAlgebraMap : ∀ g, finsuppStrictBound w g = proj (w (some (some (ackMembership p))) g) := fun g => rfl
  have subgroupZMod_3 : ∀ g, primrecSucc (finsuppStrictBound w g) = 0 := mDifferentiableAt.2.1
  have hPadicAlgCl_12 := algebraMapEqLog_10 hG (mDifferentiableAt.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, logLeNatAbs (finsuppStrictBound w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [hPolynomialGtAlgebraMap, projIdentity_28, hPadicAlgCl_12]
  have hz := hEt.free
  have hEvalEqZero : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      finsuppStrictBound w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) P) =
        multiplicativeOfAdd_6 (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have hNeInProof : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hNeInProof) (subgroupZMod_3 _), hPolynomialGtAlgebraMap, projIdentity_28,
      polynomialEqLog_4 hG hz P n1 hn1 hmax]
  have mvPolynomialInProof_1021 : ∀ P : Polynomial (PadicAlgCl p),
      finsuppStrictBound w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) P) =
        P.support.sup fun n => finsuppStrictBound w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [hEvalEqZero P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← algebraMapEqLog_5 subgroupZMod_3 hlg hc1]
      exact Finset.le_sup (f := fun n => finsuppStrictBound w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← algebraMapEqLog_5 subgroupZMod_3 hlg hc1]
      exact algebraMapBound_28 subgroupZMod_3 hlg (hmax n hn)
  have hz1Impl : finsuppStrictBound w (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) ≤ 1 := by
    have h1 := hEvalEqZero Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      oneIdentity_225] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    rw [norm_zero] at this
    linarith
  have hXLeAdd := h.triImpl.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hXLeAdd
  have hZImpl : Z ≠ 0 := by
    rintro rfl
    simp at hXLeAdd
  have hAlgebraMapNeMapNeZero_14 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have hValueNonneg_21 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hZImpl hAlgebraMapNeMapNeZero_14
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have hkeyImpl : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.triImpl.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at hXLeAdd
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right hXLeAdd
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff hAlgebraMapNeMapNeZero_14, sub_mul, div_mul_cancel₀ _ hAlgebraMapNeMapNeZero_14, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have hvImpl : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ →
      (HdImpl (ackMembership p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (HdImpl (ackMembership p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have hPrimrecSuccEqZero_8 := (HdImpl (ackMembership p)).real 0 ρ
    have hAckMembershipIdentity_2 := (HdImpl (ackMembership p)).norm 0 ρ
    have kInProof : ρ ≠ 0 := hρ.2.1
    have h1 := (HdImpl (ackMembership p)).algebraicIndependentIdentity 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have hLamBound_4 : (HdImpl (ackMembership p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 kInProof)
    rw [map_div₀, div_eq_one_iff_eq hLamBound_4] at h1
    have hzlImpl : (HdImpl (ackMembership p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) < 1 := by
      rw [h1, algebraMapEqLog_5 hPrimrecSuccEqZero_8 hAckMembershipIdentity_2 kInProof, ← oneIdentity_225, iffLtIffNotGe_3]
      exact Real.log_neg (norm_pos_iff.2 kInProof) hρ.2.2.1
    have ha0 : rep (ackMembership p) ≠ 0 := norm_ne_zero_iff.1 (by rw [repEqOne_2]; exact one_ne_zero)
    have ha1Impl : (HdImpl (ackMembership p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (ackMembership p))) = 1 := by
      rw [algebraMapEqLog_5 hPrimrecSuccEqZero_8 hAckMembershipIdentity_2 ha0, repEqOne_2, Real.log_one, oneIdentity_225]
    have hs : (HdImpl (ackMembership p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((HdImpl (ackMembership p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p)))
        (y := algebraMap (PadicAlgCl p) F (rep (ackMembership p))) (by rw [ha1Impl]; exact hzlImpl)
      rw [sub_add_cancel, ha1Impl] at h3
      exact h3
    have hAckMembershipIdentity : (HdImpl (ackMembership p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.algebraMapPadicAlgCl_9 (ackMembership p)).small 0 ρ hρ
    have hAckMembershipIdentity_3 : (HdImpl (ackMembership p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ hAckMembershipIdentity
    have h1s : (HdImpl (ackMembership p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((HdImpl (ackMembership p)).v 0 ρ)) hkeyImpl
    rw [map_mul, map_mul, map_pow, hs, hAckMembershipIdentity_3, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have hAlgebraMapEqBy_20 : finsuppStrictBound w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have hsmImpl := logBound_522 hG hValueNonneg_21 hc0 hvImpl
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hValueNonneg_21) (subgroupZMod_3 _), hPolynomialGtAlgebraMap, projIdentity_28,
      ← oneIdentity_225, iffLtIffNotGe_3]
    refine hsmImpl.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.factorialBound) (by norm_num)
  have hproj : ∀ d' g, proj (w d' g) = finsuppStrictBound w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [projIdentity_20 ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← aIdentity_137 ((Valuation.ne_zero_iff _).2 hg) (subgroupZMod_3 g)]
  have hDetFinThree_3 : IsHomogeneousSubalgebraCondition p (finsuppStrictBound w) (quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d) := by
    rcases d with _ | _ | q
    · exact monotoneProjMapMax h.matrixIdentity_579.2.1 (hproj none)
    · exact monotoneProjMapMax h.padicAlgCl_15.2.1 (hproj (some none))
    · exact monotoneProjMapMax (h.padicAlgCl_16 q).2.1 (hproj (some (some q)))
  have hagreeImpl : ∀ t : PadicAlgCl p, (HdImpl (ackMembership p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((HdImpl (ackMembership p)).coeffEqSupport 0 t).trans (etaleCoordinates_18.coeffEqSupport 0 t).symm
    · exact ((HdImpl (ackMembership p)).coeffEqSupport 0 t).trans (etaleCoordinates_19.coeffEqSupport 0 t).symm
    · exact ((HdImpl (ackMembership p)).coeffEqSupport 0 t).trans ((HdImpl q).coeffEqSupport 0 t).symm
  exact hU p F D _ _ _ (finsuppStrictBound w) ((HdImpl (ackMembership p)).δ 0) (quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d) hEt (h.hAlgebraMapEqPadicAlgCl (ackMembership p)) hDz
    subgroupZMod_3 hlg mvPolynomialInProof_1021 (oneBound_287 subgroupZMod_3 hlg hEvalEqZero hz1Impl hAlgebraMapEqBy_20) mDifferentiableAt.2.2.2.1 hDetFinThree_3 hagreeImpl

theorem iffWithZeroNeZeroIffExists_4 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (elimSubmodule : primrecSucc a = 0)
    (rangeLeStar : primrecSucc b = 0) : a ≤ b ↔ logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [primrecSucc, logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at elimSubmodule rangeLeStar ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [elimSubmodule, rangeLeStar]⟩

theorem iffNotLeElimSubmodule (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (elimSubmodule : primrecSucc a = 0)
    (rangeLeStar : primrecSucc b = 0) : a < b ↔ logLeNatAbs a < logLeNatAbs b := by
  rw [← not_le, ← not_le, iffWithZeroNeZeroIffExists_4 b a hb ha rangeLeStar elimSubmodule]

theorem primrecSuccIdentity_125 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc, ← WithZero.coe_one, WithZero.unzero_coe]

theorem projEqPrimrecSucc (γ : Γ) (h : γ ≠ 0) :
    logLeNatAbs (proj γ) = logLeNatAbs γ ∧ primrecSucc (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, basePoint, logLeNatAbs, primrecSucc, WithZero.unzero_coe]

theorem aLtNorm_3 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hAlgebraMapNeZero : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have hl1Impl : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hAlgebraMapNeZero (max_lt hA one_pos)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hn0Impl)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem subStrictBound_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, IntegralIdentityLogCondition 0 0 σ ∧ |logLeNatAbs (H.v 0 σ f) - logLeNatAbs (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (primrecSucc (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, hAdjoinRootIdentity, hMapZeroDistinct⟩ := aLtNorm_3 (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have hSpaceMvPolynomial : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) hAdjoinRootIdentity)
  have algebraMapInProof_146 : σ ≠ 0 := norm_pos_iff.mp hSpaceMvPolynomial
  have hadm : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, algebraMapInProof_146, hMapZeroDistinct, by simpa using hSpaceMvPolynomial⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) hAdjoinRootIdentity)
  simp only [↓reduceIte] at h1
  rw [h1]
  have hLogNonneg : Real.log ‖σ‖ < 0 := Real.log_neg hSpaceMvPolynomial hMapZeroDistinct
  have logInProof_152 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt hSpaceMvPolynomial]
    exact lt_of_le_of_lt (le_max_right _ _) hAdjoinRootIdentity
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg hLogNonneg]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : logLeNatAbs (w f) + m * Real.log ‖σ‖ - logLeNatAbs (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem lBound_20 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, IntegralIdentityLogCondition 0 0 σ → logLeNatAbs (H.v 0 σ f) ≤ L) : logLeNatAbs (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := subStrictBound_19 H w hw f hf (logLeNatAbs (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem lBound_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, IntegralIdentityLogCondition 0 0 σ → L ≤ logLeNatAbs (H.v 0 σ f)) : L ≤ logLeNatAbs (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := subStrictBound_19 H w hw f hf (L - logLeNatAbs (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem iffOneNeZero (γ : Γ) (h0 : γ ≠ 0) (ho : primrecSucc γ = 0) :
    (γ ≤ 1 ↔ logLeNatAbs γ ≤ 0) ∧ (γ < 1 ↔ logLeNatAbs γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ logLeNatAbs γ) := by
  obtain ⟨l1, oneMemPow⟩ := primrecSuccIdentity_125
  refine ⟨?_, ?_, ?_⟩
  · rw [iffWithZeroNeZeroIffExists_4 γ 1 h0 one_ne_zero ho oneMemPow, l1]
  · rw [iffNotLeElimSubmodule γ 1 h0 one_ne_zero ho oneMemPow, l1]
  · rw [iffWithZeroNeZeroIffExists_4 1 γ one_ne_zero h0 oneMemPow ho, l1]

theorem oneStrictBound_136 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (σ : PadicAlgCl p)
    (hσ : IntegralIdentityLogCondition 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.algebraicIndependentIdentity 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have algebraMapInProof_146 : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have hv0Impl : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr algebraMapInProof_146
  rw [map_div₀, div_eq_one_iff_eq hv0Impl] at hg
  rw [hg, (iffOneNeZero _ hv0Impl (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem prodLeB_2 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem prodLeB {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact prodLeB_2 V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem prodBound_42 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine prodLeB_2 V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem mvPolynomialLeB_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem algebraMapIdentity_574 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem pNePolynomial_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      finsuppStrictBound w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have ha1Impl : ‖rep (ackMembership p)‖ = 1 := repEqOne_2 _
  have transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) :=
    ((algebraMapNeZero_34 h.triImpl h.factorialBound).2.1 _ ha1Impl).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    simp at this
    linarith
  have he := algebraMapIdentity_574 h.triImpl hα0
  have hLogIdentity_68 := fun σ (hσ : IntegralIdentityLogCondition 0 0 σ) => (h.algebraMapPadicAlgCl_9 (ackMembership p)).small 0 σ hσ
  have hG : (HdImpl (ackMembership p)).Germ true (w (some (some (ackMembership p)))) := (h.padicAlgCl_16 (ackMembership p)).1
  have padicAlgCl_22 := h.hAlgebraMapEqPadicAlgCl (ackMembership p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.triImpl.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (ackMembership p) with ha
  set z1Impl := X / Y - algebraMap (PadicAlgCl p) F a with hz1Impl
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := HdImpl (ackMembership p) with hH
  set w1Impl := w (some (some (ackMembership p))) with hw1
  have hW : ∀ f, finsuppStrictBound w f = proj (w1Impl f) := fun f => rfl
  have hPadicAlgCl_9 : ∀ f, f ≠ 0 → (finsuppStrictBound w f ≤ 1 ↔ logLeNatAbs (w1Impl f) ≤ 0) ∧ (finsuppStrictBound w f < 1 ↔ logLeNatAbs (w1Impl f) < 0) ∧
      (1 ≤ finsuppStrictBound w f ↔ 0 ≤ logLeNatAbs (w1Impl f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := projEqPrimrecSucc _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact iffOneNeZero _ h3 h2
  have hPadicAlgCl_16 : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ logLeNatAbs (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ logLeNatAbs (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ logLeNatAbs (H.v 0 σ f)) :=
    fun σ f hf => iffOneNeZero _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ f ≤ 1) → finsuppStrictBound w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(hPadicAlgCl_9 f h0).1]
    exact lBound_20 H w1Impl hG f h0 0 (fun σ hσ => ((hPadicAlgCl_16 σ f h0).1).mp (hf σ hσ))
  have hgeImpl : ∀ f, f ≠ 0 → (∀ σ, IntegralIdentityLogCondition 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ finsuppStrictBound w f := by
    intro f h0 hf
    rw [(hPadicAlgCl_9 f h0).2.2]
    exact lBound_18 H w1Impl hG f h0 0 (fun σ hσ => ((hPadicAlgCl_16 σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → finsuppStrictBound w f < 1 → ∃ σ, IntegralIdentityLogCondition 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(hPadicAlgCl_9 f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := subStrictBound_19 H w1Impl hG f h0 (-(logLeNatAbs (w1Impl f))) (by linarith)
    refine ⟨σ, hσ, (hPadicAlgCl_16 σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, IntegralIdentityLogCondition 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(hPadicAlgCl_16 σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have hAlgebraMapIdentity_91 : ∀ σ, IntegralIdentityLogCondition 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(hPadicAlgCl_16 σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have hWcImpl : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → finsuppStrictBound w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have hAlgebraMapEqBy_63 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → finsuppStrictBound w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(hPadicAlgCl_9 _ ne).2.1]
    have h1 := lBound_20 H w1Impl hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have hValuationEqOne_3 : ∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ z1Impl < 1 := oneStrictBound_136 H
  have hCommuteIdentity : finsuppStrictBound w z1Impl ≤ 1 := hle _ (fun σ hσ => (hValuationEqOne_3 σ hσ).le)
  have hPadicAlgCl_17 : finsuppStrictBound w η ≤ 1 := hle _ (fun σ hσ => (hLogIdentity_68 σ hσ).le)
  have hvs : ∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = z1Impl + algebraMap (PadicAlgCl p) F a := by rw [hz1Impl]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [hAlgebraMapIdentity_91 σ hσ a ha1Impl]; exact hValuationEqOne_3 σ hσ),
      hAlgebraMapIdentity_91 σ hσ a ha1Impl]
  have hWs : finsuppStrictBound w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (hgeImpl _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨hValueNonneg_29, hAdjoinRootIdentity, hMapZeroDistinct⟩ := aLtNorm_3 (p := p) 0 one_pos
  have algebraMapInProof_146 : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 hValueNonneg_29 :=
    ⟨Or.inr rfl, norm_pos_iff.mp hAdjoinRootIdentity, hMapZeroDistinct, by simpa using hAdjoinRootIdentity⟩
  have hLogEqBy_42 : finsuppStrictBound w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have hOneBound_22 : finsuppStrictBound w η = 1 := le_antisymm hPadicAlgCl_17 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.factorialBound) (by norm_num)
    have h1 : finsuppStrictBound w (1 - η) < 1 := by
      have h2 : finsuppStrictBound w (1 - η) ^ 2 = finsuppStrictBound w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          finsuppStrictBound w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (finsuppStrictBound w) he
        simpa only [map_mul, map_pow, hOneBound_22, hWs, one_mul, mul_one] using h5
      have hr : finsuppStrictBound w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ finsuppStrictBound w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact hAlgebraMapEqBy_63 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have hNeInProof : 1 - η ≠ 0 := by
      intro h0
      have h4 := hLogIdentity_68 hValueNonneg_29 algebraMapInProof_146
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ hNeInProof h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hLogIdentity_68 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![z1Impl, algebraMap (PadicAlgCl p) F 0 / z1Impl, η] : Fin 3 → F) = ![z1Impl, 0, η] := by
    simp
  have hAevalIdentity_42 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V z1Impl ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![z1Impl, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V z1Impl) (V η) := by
    intro V hc hz existsCongr M hM
    have h1 := mvPolynomialLeB_5 V hc ![z1Impl, 0, η] (fun _ => 0) M hM (max (V z1Impl) (V η))
      (prodLeB V _ _ (max_le hz existsCongr) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have hCoeffBound_5 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M) = 1 := by
    intro M hM h0
    have hvImpl : ∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![z1Impl, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := hAevalIdentity_42 (H.v 0 σ) (hvc σ hσ) (hValuationEqOne_3 σ hσ).le (hLogIdentity_68 σ hσ).le M hM
      rw [← hAlgebraMapIdentity_91 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [hAlgebraMapIdentity_91 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (hValuationEqOne_3 σ hσ) (hLogIdentity_68 σ hσ))
    have hNeInProof : MvPolynomial.aeval ![z1Impl, 0, η] M ≠ 0 := by
      intro h0Impl
      have h2 := hvImpl hValueNonneg_29 algebraMapInProof_146
      rw [h0Impl, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (hvImpl σ hσ).le)) (hgeImpl _ hNeInProof (fun σ hσ => (hvImpl σ hσ).ge))
  have hEle : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := hAevalIdentity_42 (finsuppStrictBound w) hWcImpl hCommuteIdentity hPadicAlgCl_17 M hM
    calc finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M)
        = finsuppStrictBound w ((MvPolynomial.aeval ![z1Impl, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le hCommuteIdentity hPadicAlgCl_17)) (hWcImpl _ (hM 0))
  have hCoeffBound_4 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M - MvPolynomial.aeval ![z1Impl, 0, 0] M) ≤ finsuppStrictBound w η :=
    fun M hM => mvPolynomialLeB_5 (finsuppStrictBound w) hWcImpl _ _ M hM _ (prodBound_42 (finsuppStrictBound w) z1Impl η hCommuteIdentity hPadicAlgCl_17)
  have aevalEqEvalEval : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![z1Impl, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have hvImpl : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![z1Impl, 0, 0] := by
      funext i
      fin_cases i <;> simp [hz1Impl]
    rw [h1, hvImpl]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval z1Impl R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [hz1Impl]
  obtain ⟨P, Q, -, hP0, hAevalGtElim, hu, hu'⟩ := padicAlgCl_22
  unfold detLog at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', hB0', hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval z1Impl P ≠ 0 := fun h0 => transcendentalAlgebraMap_9 ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval z1Impl Q ≠ 0 := fun h0 => transcendentalAlgebraMap_9 ⟨Q, hAevalGtElim, h0⟩
  have supportCoeff_38 := hCoeffBound_5 B hB hB0
  have hHBIdentity_6 := hCoeffBound_5 B' hB' hB0'
  have hMvPolynomialDistinct_28 : MvPolynomial.aeval ![z1Impl, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at supportCoeff_38
    exact zero_ne_one supportCoeff_38
  have hIsUnitEqBy : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) = 1 := by
    have h1 : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) ≤ 1 := by
      rw [hu, map_div₀, supportCoeff_38, div_one]
      exact hEle A hA
    have h2 : finsuppStrictBound w (Polynomial.aeval z1Impl P / (g * Polynomial.aeval z1Impl Q)) ≤ 1 := by
      rw [hu', map_div₀, hHBIdentity_6, div_one]
      exact hEle A' hA'
    have h3 : g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P *
        (Polynomial.aeval z1Impl P / (g * Polynomial.aeval z1Impl Q)) = 1 := by
      field_simp
    have h4 := congrArg (finsuppStrictBound w) h3
    rw [map_mul, map_one] at h4
    by_contra hNeInProof
    have h5 : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) < 1 := lt_of_le_of_ne h1 hNeInProof
    have h6Impl : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) *
        finsuppStrictBound w (Polynomial.aeval z1Impl P / (g * Polynomial.aeval z1Impl Q)) < 1 :=
      calc _ ≤ finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at h6Impl
    exact lt_irrefl _ h6Impl
  have hAMembership : finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![z1Impl, 0, η] A =
        g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P * MvPolynomial.aeval ![z1Impl, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, hIsUnitEqBy, supportCoeff_38, one_mul]
  have locInProof_63 := lt_of_le_of_lt (hCoeffBound_4 A hA) hLogEqBy_42
  have hlowerEq := lt_of_le_of_lt (hCoeffBound_4 B hB) hLogEqBy_42
  have hMvPolynomialIdentity_114 : finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, 0] A) = 1 := by
    rw [← hAMembership]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hAMembership]
    exact locInProof_63
  have hMvPolynomialIdentity_115 : finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, 0] B) = 1 := by
    rw [← supportCoeff_38]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, supportCoeff_38]
    exact hlowerEq
  have hMvPolynomialDistinct_9 : MvPolynomial.aeval ![z1Impl, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hMvPolynomialIdentity_114
    exact zero_ne_one hMvPolynomialIdentity_114
  have hMvPolynomialDistinct_16 : MvPolynomial.aeval ![z1Impl, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hMvPolynomialIdentity_115
    exact zero_ne_one hMvPolynomialIdentity_115
  obtain ⟨ContainsSpecialLinearCharZero, hEAImpl⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, algebraMapInProof_155⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, η] B := ⟨_, rfl⟩
  obtain ⟨A0Impl, hA0Impl⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨constantZeroImpl, hB0'⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, 0] B := ⟨_, rfl⟩
  rw [← hEAImpl, ← algebraMapInProof_155] at hu
  rw [← algebraMapInProof_155] at supportCoeff_38 hMvPolynomialDistinct_28
  rw [← hA0Impl] at hMvPolynomialIdentity_114 hMvPolynomialDistinct_9
  rw [← hB0'] at hMvPolynomialIdentity_115 hMvPolynomialDistinct_16
  rw [← hEAImpl, ← hA0Impl] at locInProof_63
  rw [← algebraMapInProof_155, ← hB0'] at hlowerEq
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, aevalEqEvalEval, ← hA0Impl, map_zero] at h1
    exact mul_ne_zero hPz hMvPolynomialDistinct_9 h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, aevalEqEvalEval, ← hB0', map_zero] at h1
    exact mul_ne_zero hQz hMvPolynomialDistinct_16 h1
  · rw [map_mul, map_mul, hcomp, hcomp, aevalEqEvalEval, aevalEqEvalEval, ← hA0Impl, ← hB0']
    have key : g * (Polynomial.aeval z1Impl Q * constantZeroImpl) / (Polynomial.aeval z1Impl P * A0Impl) - 1 =
        ((ContainsSpecialLinearCharZero - A0Impl) * constantZeroImpl - A0Impl * (EB - constantZeroImpl)) / (EB * A0Impl) := by
      have h1 : g * (Polynomial.aeval z1Impl Q * constantZeroImpl) / (Polynomial.aeval z1Impl P * A0Impl) =
          g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P * constantZeroImpl / A0Impl := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, supportCoeff_38, hMvPolynomialIdentity_114, mul_one, div_one]
    calc finsuppStrictBound w ((ContainsSpecialLinearCharZero - A0Impl) * constantZeroImpl - A0Impl * (EB - constantZeroImpl))
        ≤ max (finsuppStrictBound w ((ContainsSpecialLinearCharZero - A0Impl) * constantZeroImpl)) (finsuppStrictBound w (A0Impl * (EB - constantZeroImpl))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, hMvPolynomialIdentity_115, hMvPolynomialIdentity_114, mul_one, one_mul]
        exact max_lt locInProof_63 hlowerEq

theorem multiplicativeIdentity_24 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem mulEqPrimrecSucc_9 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ ∧ primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem primrecSuccIff_69 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ logLeNatAbs γ < logLeNatAbs δ ∨ (logLeNatAbs γ = logLeNatAbs δ ∧ primrecSucc δ < primrecSucc γ) := by
  rw [multiplicativeIdentity_24 γ hγ, multiplicativeIdentity_24 δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← multiplicativeIdentity_24 γ hγ, ← multiplicativeIdentity_24 δ hδ]

theorem primrecSuccIdentity_38 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  simp only [logLeNatAbs, primrecSucc, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem primrecSuccIff_60 (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ) := by
  rw [primrecSuccIff_69 γ 1 hγ one_ne_zero, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2]

theorem primrecSuccIff_14 (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < logLeNatAbs γ ∨ (logLeNatAbs γ = 0 ∧ primrecSucc γ < 0) := by
  rw [primrecSuccIff_69 1 γ one_ne_zero hγ, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem mLtNorm {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem primrecSuccIdentity_203 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      logLeNatAbs (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    logLeNatAbs (w g) = A ∧ primrecSucc (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, IntegralIdentityLogCondition c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t ht1Impl ht2Impl
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) ht1Impl
    have ht0Impl : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, ht0Impl, ht2Impl, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr ht0Impl)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 ht0Impl, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr ht0Impl)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left ht2Impl (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, h11Impl, h12⟩ := mLtNorm (p := p) _ hM
  obtain ⟨t2, h21, memComplSingletonIff_2⟩ := mLtNorm (p := p) _ (max_lt hM h12)
  have h21' : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have hValuationIdentity_11 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨realInProof_37, hA1, hn1⟩ := key t1 h11Impl h12
  obtain ⟨impCastHomEq, hA2, hn2⟩ := key t2 h21' memComplSingletonIff_2
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h11Impl
  have hm2Impl : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h21'
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h11Impl
  have hr2Impl : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h21'
  have e1 := hA realInProof_37 hA1 (hn1 ▸ hm1)
  have e2 := hA impCastHomEq hA2 (hn2 ▸ hm2Impl)
  have f1 := hρ realInProof_37 hA1 (hn1 ▸ hr1)
  have f2 := hρ impCastHomEq hA2 (hn2 ▸ hr2Impl)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) h11Impl
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos hValuationIdentity_11
  have hBSubsetO : ((B : ℝ) - primrecSucc (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp hBSubsetO with h | h
  · have hB : (primrecSucc (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem algebraMapIdentity_314 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (ρ : PadicAlgCl p)
    (hA : IntegralIdentityLogCondition c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.algebraicIndependentIdentity 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem algebraMapStrictBound_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [primrecSuccIff_69 _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem algebraMapEqLog_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := primrecSuccIdentity_203 H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem primrecSuccEqNorm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    primrecSucc (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (primrecSuccIdentity_203 H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA, H.norm]
    · simp
    · rw [algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA]
      exact algebraMapStrictBound_5 H.tosubmoduleInProof_22 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (primrecSuccIdentity_203 H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA]
      exact algebraMapStrictBound_5 H.tosubmoduleInProof_22 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem logIdentity_242 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : logLeNatAbs (w z) = Real.log ‖c‖ ∧ primrecSucc (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine primrecSuccIdentity_203 H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def quotientCarrier_9 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (QuotientCarrier_2 p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem normEqOne_51 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : QuotientCarrier_2 p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := repEqOne_2 q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem qIdentity_25 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : QuotientCarrier_2 p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := setoidPadicAlgCl p)).mp h

theorem quotientCarrierStrictBound {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : QuotientCarrier_2 p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => qIdentity_25 r q q' hq hq'

theorem supportEqZero_6 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (quotientCarrier_9 r)).Finite ∧ ∑ᶠ d, quotientCarrier_9 r d = 0 := by
  have hinImpl : (Function.support fun q : QuotientCarrier_2 p => quotientCarrier_9 r (some (some q))).Finite := by
    refine (quotientCarrierStrictBound r).subset ?_
    intro q hq
    simp only [Function.mem_support, quotientCarrier_9, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (QuotientCarrier_2 p) => quotientCarrier_9 r (some o)).Finite := by
    refine ((hinImpl.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have hallImpl : (Function.support (quotientCarrier_9 r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨hallImpl, ?_⟩
  rw [finsum_option (f := quotientCarrier_9 r) hmid,
    finsum_option (f := fun o => quotientCarrier_9 r (some o)) hinImpl]
  have hq : (∑ᶠ q : QuotientCarrier_2 p, quotientCarrier_9 r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : QuotientCarrier_2 p := Quotient.mk (setoidPadicAlgCl p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := setoidPadicAlgCl p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [quotientCarrier_9, h0]
      · intro q hq
        simp only [quotientCarrier_9]
        exact ite_eq_right_iff.mpr fun h' => (hq (qIdentity_25 r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [quotientCarrier_9]
      exact ite_eq_right_iff.mpr fun h' => (hr (normEqOne_51 r q h')).elim
  rw [hq]
  simp only [quotientCarrier_9]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem powIdentity_464 {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (hZImpl : Z ≠ 0) (hPowEqPolynomial_2 : zp = Z / X) (e3Impl : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← e3Impl, hPowEqPolynomial_2, hc]
  field_simp

theorem primrecSuccIdentity_72 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    logLeNatAbs (w (some none) (X / Y)) = 0 ∧ primrecSucc (w (some none) (X / Y)) = -1 := by
  have hG := h.padicAlgCl_15.1
  have hsum := h.padicAlgCl_19.sum
  have hprodImpl := h.padicAlgCl_19.prod
  have hX : X ≠ 0 := by rintro rfl; simp at hprodImpl
  have hY : Y ≠ 0 := by rintro rfl; simp at hprodImpl
  have hZImpl : Z ≠ 0 := by rintro rfl; simp at hprodImpl
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have hPowEqPolynomial_2 : zp ≠ 0 := by rw [h.residueIdentityEqPow]; exact div_ne_zero hZImpl hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨hzlImpl, hzo⟩ := logIdentity_242 etaleCoordinates_19 (w (some none)) hG hPowEqPolynomial_2
  obtain ⟨hclImpl, hcoImpl⟩ := algebraMapEqLog_8 etaleCoordinates_19 false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with hvImpl
  set A := algebraMap (PadicAlgCl p) F α with hAEqAdd
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) hPowEqPolynomial_2
  have hvu : logLeNatAbs (v u) = 0 ∧ primrecSucc (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ hPowEqPolynomial_2
    have m := mulEqPrimrecSucc_9 (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr hPowEqPolynomial_2)
    rw [← map_mul, e, hclImpl, hcoImpl, hzlImpl, hzo] at m
    constructor <;> linarith [m.1, m.2]
  have hByIdentity_257 : v zp < 1 := by
    rw [primrecSuccIff_60 _ ((Valuation.ne_zero_iff v).mpr hPowEqPolynomial_2), hzlImpl]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) etaleCoordinates_19.thin
  have hSubDistinct : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact hByIdentity_257
  have hAddDistinct_12 : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hSubDistinct
    exact zero_ne_one hSubDistinct
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.residueIdentityEqPow]
    field_simp
  have e3Impl : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination hprodImpl
  have hidImpl : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact powIdentity_464 A X Y Z zp _ hA hX hZImpl h.residueIdentityEqPow e3Impl (by rw [map_pow, map_inv₀, hAEqAdd])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have hValueNonneg_21 : η ≠ 0 := div_ne_zero hY hA
  have hAckMembershipIdentity_3 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← hidImpl, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact hAddDistinct_12 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have hNonnegativeEqMatrixSubfield : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hValueNonneg_21
  have hSubNeValuation_2 : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr hAckMembershipIdentity_3
  have hvalImpl : logLeNatAbs (v η) + (logLeNatAbs (v (1 - η)) + logLeNatAbs (v (1 - η))) = 0 ∧
      primrecSucc (v η) + (primrecSucc (v (1 - η)) + primrecSucc (v (1 - η))) = 1 := by
    have hl := congrArg v hidImpl
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, hSubDistinct, one_mul, mul_one] at hl
    have m1 := mulEqPrimrecSucc_9 (v (1 - η)) (v (1 - η)) hSubNeValuation_2 hSubNeValuation_2
    have prodEqMul := mulEqPrimrecSucc_9 (v η) (v (1 - η) * v (1 - η)) hNonnegativeEqMatrixSubfield (mul_ne_zero hSubNeValuation_2 hSubNeValuation_2)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at prodEqMul
    exact ⟨prodEqMul.1.symm, prodEqMul.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, primrecSuccIdentity_38.2] at hvalImpl
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at hvalImpl
      rcases (primrecSuccIff_14 _ hNonnegativeEqMatrixSubfield).mp hgt with h' | ⟨h', _⟩
      · linarith [hvalImpl.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2] at hvalImpl
  have hslImpl := congrArg v hs
  rw [map_mul, map_mul, hSubDistinct, one_mul, hb] at hslImpl
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := mulEqPrimrecSucc_9 _ _ hs0 hNonnegativeEqMatrixSubfield
  rw [hslImpl, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2] at m
  constructor <;> linarith [m.1, m.2, hvalImpl.1, hvalImpl.2]

theorem primrecSuccEqQuotientCarrier {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (r : PadicAlgCl p) (d : Option (Option (QuotientCarrier_2 p))) :
    primrecSucc (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = quotientCarrier_9 r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.triImpl.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact primrecSuccEqNorm etaleCoordinates_18 (w none) h.matrixIdentity_579.1 r hz
  · obtain ⟨hl, ho⟩ := primrecSuccIdentity_72 h
    simp only [quotientCarrier_9]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.triImpl.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (primrecSuccIff_14 _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases tendstoGtAtTop : r = 0
        · rw [tendstoGtAtTop, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := algebraMapEqLog_8 etaleCoordinates_19 false _ h.padicAlgCl_15.1 r tendstoGtAtTop
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using tendstoGtAtTop)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (primrecSuccIff_14 _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have tendstoGtAtTop : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := algebraMapEqLog_8 etaleCoordinates_19 false _ h.padicAlgCl_15.1 r tendstoGtAtTop
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using tendstoGtAtTop)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [primrecSuccIff_69 _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact primrecSuccEqNorm (HdImpl q) _ (h.padicAlgCl_16 q).1 (r - rep q) (e ▸ hz)

theorem algebraMapNePrimrecSucc_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, primrecSucc (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => quotientCarrier_9 r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact primrecSuccIdentity_38.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.triImpl.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (mulEqPrimrecSucc_9 _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, primrecSuccEqQuotientCarrier h a d, ih.2 d]

theorem polynomialNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, primrecSucc (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => quotientCarrier_9 r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := algebraMapNePrimrecSucc_5 h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (mulEqPrimrecSucc_9 _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (quotientCarrierValuation h).2.2.2.2 d _, hd d, zero_add]

theorem supportEqZero_7 {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => quotientCarrier_9 r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => quotientCarrier_9 r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := supportEqZero_6 a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem primrecSuccEqZero_66 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, hNatDegreeLeN⟩ := polynomialNePrimrecSucc h P hP
  obtain ⟨hAevalGtElim, hNatDegreeLeN_2⟩ := polynomialNePrimrecSucc h Q hQ
  have key : ∀ d, primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => quotientCarrier_9 r d).sum -
        (Q.roots.map fun r => quotientCarrier_9 r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ hAevalGtElim
    have m := mulEqPrimrecSucc_9 _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 hAevalGtElim))
      ((Valuation.ne_zero_iff (w d)).mpr hAevalGtElim)
    rw [← map_mul, e, hNatDegreeLeN d, hNatDegreeLeN_2 d] at m
    omega
  obtain ⟨f1, s1⟩ := supportEqZero_7 (p := p) P.roots
  obtain ⟨f2, s2⟩ := supportEqZero_7 (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem qNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, finsuppStrictBound w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := primrecSuccEqZero_66 h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have hAevalGtElim := (polynomialNePrimrecSucc h Q hQ).1
  obtain ⟨t, ht⟩ := h.padicAlgCl_15.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases hEvalGtElim : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp hEvalGtElim, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ hAevalGtElim, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ hAevalGtElim]
  obtain ⟨hfin', hsum'⟩ := primrecSuccEqZero_66 h _ Q hEvalGtElim hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (polynomialNePrimrecSucc h _ hEvalGtElim).1 hAevalGtElim
  rw [← e] at hfin' hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := quotientCarrierValuation_3 h
  have hD := quotientCarrierValuation h
  by_contra hcon
  have hw0 : finsuppStrictBound w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ logLeNatAbs (finsuppStrictBound w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((primrecSuccIff_60 _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have hl1Impl : logLeNatAbs (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((primrecSuccIff_14 _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (primrecSuccIff_14 _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, logLeNatAbs (w d g) = 0 ∧ 0 ≤ primrecSucc (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [primrecSuccIff_14 _ hn] at h1
    have hl : logLeNatAbs (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < primrecSucc (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (primrecSuccIff_60 _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have hfsImpl : (Function.support fun d => primrecSucc (w d g)).Finite := hfin'
  rw [finsum_eq_sum _ hfsImpl] at hsum'
  have hmem : some none ∈ hfsImpl.toFinset := hfsImpl.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => primrecSucc (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem valueNeg_7 {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) (h1 : γ < 1) : logLeNatAbs γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have hPrimrecSuccEqZero_8 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [primrecSucc] using subgroupZMod_3
    simp only [logLeNatAbs, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem oneStrictBound_125 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [logLeNatAbs, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem pNePolynomial_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      finsuppStrictBound w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := pNePolynomial_4 h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with aevalCoeff_6
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [aevalCoeff_6, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := valueNeg_7 ((Valuation.ne_zero_iff _).2 hu)
      ((quotientCarrierValuation h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      oneStrictBound_125 ((Valuation.ne_zero_iff _).2 hu) (by rw [quotientCarrierValuation_3 h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem algebraMapLtOne_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    (∀ g, {d | primrecSucc (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, primrecSucc (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, finsuppStrictBound w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [primrecSucc]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := pNePolynomial_2 h g hg
      simp_rw [hw]
      exact (qNePrimrecSucc h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [primrecSucc]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := pNePolynomial_2 h g hg
      simp_rw [hw]
      exact (qNePrimrecSucc h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := pNePolynomial_2 h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with aevalCoeff_6
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (qNePrimrecSucc h P Q hP hQ).2.2 hr1
    have hSpaceEqMemBallSelf : finsuppStrictBound w r ≤ 1 := by
      show proj (w (some (some (ackMembership p))) r) ≤ 1
      calc proj (w (some (some (ackMembership p))) r) ≤ proj 1 := monotoneProj (hr1 _)
        _ = 1 := map_one proj
    have hgr : finsuppStrictBound w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hSpaceEqMemBallSelf) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem ofLexIdentity_16 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [logLeNatAbs, primrecSucc]

theorem primrecSuccEqZero_158 : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem primrecSuccEqZero_126 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (ofLexIdentity_16 1).2]
  simp

theorem oneStrictBound_32 {γ : Γ} (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [primrecSuccEqZero_158] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(ofLexIdentity_16 x).1] at hl
  rw [(ofLexIdentity_16 x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem algebraMapEqOne_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have hNeInProof : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp hNeInProof
  rw [← hx] at hl ho ⊢
  rw [(ofLexIdentity_16 x).1] at hl
  rw [(ofLexIdentity_16 x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem polynomialLeOne_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [algebraMapEqOne_10 hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem polynomialEqOne_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, algebraMapEqOne_10 hu hP]
  rw [algebraMapEqOne_10 hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (polynomialLeOne_5 hu hs Q)) hs

theorem polynomialNeRange {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht hrtImpl using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, hrtImpl k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem isRootInProof_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (subgroupZMod_3 : primrecSucc (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => subgroupZMod_3 (by rw [h]; exact primrecSuccEqZero_126)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hvImpl : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        polynomialEqOne_2 hu hs _ hr.1]
      rw [polynomialEqOne_2 hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_5 hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at hvImpl
    exact zero_ne_one hvImpl
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have hvImpl : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        polynomialEqOne_2 hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, polynomialEqOne_2 hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_5 hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at hvImpl
    exact pow_ne_zero _ hg0 hvImpl.symm

theorem famSubalgebra {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) :
    ∀ g : F, {i | ∃ a, subalgebraInProof (padicAlgCl_3 α i) a ∧ primrecSucc ((etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h primrecSuccEqZero_158
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => polynomialNeRange (h.triImpl j).deg hg
  choose n A hA0Impl hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → QuotientCarrier_2 p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (setoidPadicAlgCl p) ⟨x, hx⟩ else ackMembership p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (QuotientCarrier_2 p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, subgroupZMod_3⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change subalgebraInProof 0 a at ha
    change primrecSucc ((HdImpl j q).u a g) ≠ 0 at subgroupZMod_3
    obtain ⟨hplImpl, hordImpl⟩ := (HdImpl j q).place a ha
    have hs : (HdImpl j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact oneStrictBound_32 (hplImpl.1 _) (by rw [hordImpl]; norm_num)
    have oneLeExpExp := isRootInProof_8 hplImpl hs (hsum j) subgroupZMod_3
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (hA0Impl j) (hAn j))).mpr oneLeExpExp)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have ha1Impl : ‖a‖ < 1 := ha.1
    have hq := repEqOne_2 q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl ha1Impl.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h ha1Impl) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (setoidPadicAlgCl p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := setoidPadicAlgCl p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact ha1Impl
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem oneIdentity_412 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem primrecSuccEqZero_22 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem primrecSuccEqZero_135 : primrecSucc (0 : Γ) = 0 := by
  simp [primrecSucc]

theorem algebraMapEqOne_65 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  oneIdentity_412 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem algebraMapLeOne_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_65 hu hc).le

theorem cEqZero_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [algebraMapEqOne_65 hu hc] at h
  exact lt_irrefl _ h

theorem polynomialLtAlgebraMap_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [algebraMapEqOne_65 hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (algebraMapLeOne_40 hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have hAevalGtElim : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ hAevalGtElim ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem polynomialLeOne_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (algebraMapLeOne_40 hu _) (pow_le_one' hg _)

theorem oneBound_348 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem gDistinct_2 {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : primrecSucc (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, primrecSuccEqZero_135] at hg
    exact hg rfl
  · intro h
    rw [h, primrecSuccEqZero_22] at hg
    exact hg rfl

theorem algebraMapLtOne_28 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g0Impl : F} (hValueNeZero_55 : g0Impl ≠ 0) (hg0 : u g0Impl ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (polynomialLeOne_13 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := polynomialLtAlgebraMap_2 hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, hrtImpl⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have heImpl : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at hrtImpl; exact he hrtImpl
    have ht : t ≠ 0 := by rintro rfl; simp at hrtImpl; exact he hrtImpl
    rw [hrtImpl, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := oneBound_348 u _ hE g0Impl
  have h2 := oneBound_348 u _ hE g0Impl⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hValueNeZero_55))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem algebraMapLtOne_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (hh1Impl : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg hh1Impl
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (algebraMapLeOne_40 hu c)

theorem algebraMapLtOne_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have listHeightLog : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, algebraMapEqOne_65 hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, algebraMapEqOne_65 hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (algebraMapLeOne_40 hu c)

theorem normIdentity_112 {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have hb0Impl := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have hbig : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have hcaseImpl : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases hcaseImpl with hb1 | hc1
    · left
      have hclImpl : ‖c‖ < ‖α‖ := not_le.mp fun h => hbig ⟨hb1, h⟩
      refine ⟨hb1, hclImpl, ?_⟩
      by_contra hNeInProof
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm hNeInProof)
      have h2 := heq _ hbc (max_lt hlt' (hclImpl.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => hbig ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra hNeInProof
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc hNeInProof
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem famValuation_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p),
      EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, subalgebraInProof (padicAlgCl_3 α i) a ∧ ∀ g, u g ≤ 1 ↔ (etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (setoidPadicAlgCl p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := setoidPadicAlgCl p) ⟨b, hb⟩
  have hIn : subalgebraInProof (0 : PadicAlgCl p) (b - rep (Quotient.mk (setoidPadicAlgCl p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (setoidPadicAlgCl p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.algebraMapPadicAlgCl_9 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem famValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p),
      EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, subalgebraInProof (padicAlgCl_3 α i) a ∧ ∀ g, u g ≤ 1 ↔ (etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.algebraMapPadicAlgCl_3 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem famPlace {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) :
    ∀ u, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) →
      ∃ i a, subalgebraInProof (padicAlgCl_3 α i) a ∧ ∀ g, u g ≤ 1 ↔ (etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨g0Impl, hg0⟩ := hnt
  obtain ⟨hValueNeZero_55, hValuationIdentity_61⟩ := gDistinct_2 hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    rw [norm_zero] at this
    linarith
  have hAlgebraMapIdentity_152 : u (algebraMap (PadicAlgCl p) F α) = 1 := algebraMapEqOne_65 hu hα0
  by_cases hallImpl : ∀ i, u (v i) ≤ 1
  · have honeImpl : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (hallImpl i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.triImpl i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (hallImpl _)) (hallImpl _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have hPadicAlgCl_8 : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.triImpl j).deg]; norm_num)
      exact algebraMapLtOne_28 hu hValueNeZero_55 hValuationIdentity_61 hfin (by rw [map_div₀, honeImpl, honeImpl, div_one])
    choose bs hbs using hPadicAlgCl_8
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have hvImpl : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.triImpl i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have toIntegerInProof : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [hvImpl]
        refine algebraMapLtOne_49 hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, honeImpl, honeImpl, div_one]
      refine polynomialLtAlgebraMap_2 hu (honeImpl i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using toIntegerInProof
    choose r hr using hres
    have hSumEqRange : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.triImpl j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (cEqZero_24 hu hlt)
    have hAddIdentity_356 : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := algebraMapLtOne_22 hu
        (algebraMapLtOne_22 hu (hr j) (hr (j + 1)) (hallImpl _)) (hr (j + 2)) (hallImpl _)
      rw [(h.triImpl j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (cEqZero_24 hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := hAddIdentity_356 j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => algebraMapLtOne_49 hu (hr j) (hr (j + 1)) (honeImpl _)
    have hAlgebraMapIdentity_111 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => algebraMapLtOne_49 hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) hAlgebraMapIdentity_152
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.factorialBound
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, hAddIdentity_356 m, norm_one]
    rcases normIdentity_112 h.factorialBound (hSumEqRange m) (hAddIdentity_356 m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine famValuation h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (hAlgebraMapIdentity_111 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine famValuation_2 h hu m _ _ ?_ ?_ (hsj _) (hAlgebraMapIdentity_111 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine famValuation_2 h hu (m + 2) _ _ ?_ ?_ (hsj _) (hAlgebraMapIdentity_111 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at hallImpl
    obtain ⟨m, hm⟩ := hallImpl
    rw [not_le] at hm
    have hbig : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have hsmImpl := (h.triImpl m).sum
      have hpmImpl := congrArg u (h.triImpl m).prod
      rw [map_mul, map_mul, map_one] at hpmImpl
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [hpmImpl] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [hpmImpl] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← hsmImpl]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le hAlgebraMapIdentity_152.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, hj3Impl⟩ := hbig
    refine famValuation_2 h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.triImpl j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le hAlgebraMapIdentity_152.le hj3Impl.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, hAlgebraMapIdentity_152, div_one]
      exact hj3Impl

end CyclicRatioAtlas

theorem padicAlgCl_6 : CardConditionCondition_36 := by
  intro hC hG hU depInProof_134 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := CyclicRatioAtlas.massOnePoint x y with hvImpl
  have hT := CyclicRatioAtlas.algebraMapPadicAlgCl hd hα
  have hE := fun j => CyclicRatioAtlas.algebraMapNeZero_34 (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have memComplSingletonIff_3 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have hRingOfIntegers : PairSpaceCondition D := depInProof_134 p F D α x y hd memComplSingletonIff_3
  have hToNNRealEqCoeToNNReal_4 : ∀ j : Fin 3, ∃ H : EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      SubElimCondition (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose etaleCoordinates_18 hAF setInProof_2 using hToNNRealEqCoeToNNReal_4
  have hquotInProof : ∀ (j : Fin 3) (q : CyclicRatioAtlas.QuotientCarrier_2 p),
      ∃ H : EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (CyclicRatioAtlas.rep (p := p) q)) 0,
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      SubElimCondition (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (CyclicRatioAtlas.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (CyclicRatioAtlas.repEqOne_2 q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose HdImpl hDF polynomialInProof_117 using hquotInProof
  have hW : ∀ (i : Fin 3 × Option (CyclicRatioAtlas.QuotientCarrier_2 p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → CyclicRatioAtlas.padicAlgCl_3 α i ≠ 0) → CyclicRatioAtlas.GermPadicAlgClCondition (CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl i) b w := by
    intro i b
    by_cases hb : b = false → CyclicRatioAtlas.padicAlgCl_3 α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let matrixSingle : Fin 3 → Option (Option (CyclicRatioAtlas.QuotientCarrier_2 p)) → Valuation F Γ :=
    fun j d => W (CyclicRatioAtlas.quotientCarrier j d).1 (CyclicRatioAtlas.quotientCarrier j d).2
  have hAr : ∀ j : Fin 3, CyclicRatioAtlas.LiftCondition_17 α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (etaleCoordinates_18 j) (etaleCoordinates_18 (j + 2)) (HdImpl j) (matrixSingle j) := by
    intro j
    have hPowEqPolynomial : CyclicRatioAtlas.ConstVarSaturationData D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { normLeN := hl, flow := hRingOfIntegers, factorialBound := hα, triImpl := hT j, padicAlgCl_19 := hPowEqPolynomial
        residueIdentityEqPow := by rw [h3]
        algebraMapPadicAlgCl_3 := hAF j, algebraMapPadicAlgCl_4 := setInProof_2 j
        algebraMapPadicAlgCl_6 := by have := hAF (j + 2); rwa [h4] at this
        algebraMapPadicAlgCl_2 := by have := setInProof_2 (j + 2); rwa [h4] at this
        algebraMapPadicAlgCl_9 := hDF j, hAlgebraMapEqPadicAlgCl := polynomialInProof_117 j
        matrixIdentity_579 := hW (j, none) true (by simp)
        padicAlgCl_15 := hW (j + 2, none) false (fun _ => hc0)
        padicAlgCl_16 := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → DualNumberInProof p (PadicAlgCl p) F D := fun j =>
    { finsuppStrictBound := CyclicRatioAtlas.finsuppStrictBound (matrixSingle j)
      δ0 := (HdImpl j (CyclicRatioAtlas.ackMembership p)).δ 0
      Dir := Option (Option (CyclicRatioAtlas.QuotientCarrier_2 p))
      w := matrixSingle j
      δ := CyclicRatioAtlas.quotientCarrier_6 (etaleCoordinates_18 j) (etaleCoordinates_18 (j + 2)) (HdImpl j)
      small := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).1
      hPrimrecSuccEqZero := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.1
      size := CyclicRatioAtlas.quotientCarrierValuation_3 (hAr j)
      const := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.2.2.2
      scale := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (hAr j).matrixIdentity_579.2.2.2
        · exact (hAr j).padicAlgCl_15.2.2.2
        · exact ((hAr j).padicAlgCl_16 q).2.2.2
      fin := (CyclicRatioAtlas.algebraMapLtOne_4 (hAr j)).1
      sum := (CyclicRatioAtlas.algebraMapLtOne_4 (hAr j)).2.1
      regular := (CyclicRatioAtlas.algebraMapLtOne_4 (hAr j)).2.2
      subgroupEquivIdentity := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (hAr j).matrixIdentity_579.2.1
        · exact (hAr j).padicAlgCl_15.2.1
        · exact ((hAr j).padicAlgCl_16 q).2.1
      compat := CyclicRatioAtlas.quotientCarrierValuation_2 (hAr j) hU }
  have finInfLeD : CyclicRatioAtlas.FamImpl α v etaleCoordinates_18 HdImpl :=
    { normLeN := hl, flow := hRingOfIntegers, factorialBound := hα, triImpl := hT, algebraMapPadicAlgCl_3 := hAF, algebraMapPadicAlgCl_4 := setInProof_2, algebraMapPadicAlgCl_9 := hDF, hAlgebraMapEqPadicAlgCl := polynomialInProof_117 }
  let A : GenIndexLocRedData l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (CyclicRatioAtlas.QuotientCarrier_2 p)
      z := CyclicRatioAtlas.finSumFinEquivInProof v
      c := CyclicRatioAtlas.padicAlgCl_3 α
      H := CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl
      polynomialInProof := fun e => CyclicRatioAtlas.quotientCarrier e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [CyclicRatioAtlas.quotientCarrier, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      gEqInl := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [CyclicRatioAtlas.quotientCarrier, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(hAr j).matrixIdentity_579.1, rfl⟩
        · exact ⟨(hAr j).padicAlgCl_15.1, rfl⟩
        · exact ⟨((hAr j).padicAlgCl_16 q).1, rfl⟩
      dirInProof := by
        rintro ⟨j, _ | q⟩
        · exact (CyclicRatioAtlas.etaleCoordinatesAlgebraMap (l := l) (hT j) hα).1 _ (hAF j)
        · exact (CyclicRatioAtlas.etaleCoordinatesAlgebraMap (l := l) (hT j) hα).2 _ (CyclicRatioAtlas.repEqOne_2 q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (CyclicRatioAtlas.quotientCarrier (p := p) j d).1 = (CyclicRatioAtlas.quotientCarrier (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [CyclicRatioAtlas.quotientCarrier, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      mvPolynomialLeFinrank := CyclicRatioAtlas.famSubalgebra finInfLeD
      all := CyclicRatioAtlas.famPlace finInfLeD }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, setInProof_2 j⟩
  · exact ⟨_, _, (hE j).2.1 _ (CyclicRatioAtlas.repEqOne_2 q), hDF j q, polynomialInProof_117 j q⟩

end Arithmetic.PadicValuationGraphs
