module
public import P.BombieriLangHeights.ExplicitHeights.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem addBound_9 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem boundedDegree {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded e Q)
    (he : e ≤ e') : Bounded e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : AlgOfSize e y a) (he : e ≤ e') : AlgOfSize e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb he, hz⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (e : ℕ) : Bounded e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem algOfSize_26 (hS : SizeCalculus.ModelCondition G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : AlgOfSize e (P.x ∘ T) a) (hb : AlgOfSize e (P.x ∘ T) b) :
    AlgOfSize (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (indepInProof_9 P T hind) e a b ha hb).2.1

private theorem algOfSize_7 (hS : SizeCalculus.ModelCondition G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : AlgOfSize e (P.x ∘ T) a) : AlgOfSize (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (indepInProof_9 P T hind) e a a ha ha).2.2.2.1

private theorem algOfSize_19 (hS : SizeCalculus.ModelCondition G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : AlgOfSize e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    AlgOfSize (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (indepInProof_9 P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem matrixDetEqProd (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) :
    P.matrixDet (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.aevalEqPolynomial j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.matrixDet, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem algOfSizeGt_2 (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hP : AlgebraicIndependentAlgOfSize g P T)
    (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, QuotOfSize g P.x (u l)) :
    (∀ b, AlgOfSize (G^[6] g) (P.x ∘ T) (P.x b) ∧ AlgOfSize (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, AlgOfSize (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, AlgOfSize (G^[6] g) (P.x ∘ T) (u l) ∧ AlgOfSize (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, AlgOfSize (G^[6] g) (P.x ∘ T) (P.matrixDet (u ∘ I)) ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (P.matrixDet (u ∘ I))⁻¹ ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I))) ∧
    ∀ j b, AlgOfSize (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have hNLeAdd : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := addBound_9 hG g
  have h1 : G g ≤ G^[2] g := addBound_9 hG _
  have h2 : G^[2] g ≤ G^[3] g := addBound_9 hG _
  have h3 : G^[3] g ≤ G^[4] g := addBound_9 hG _
  have h4 : G^[4] g ≤ G^[5] g := addBound_9 hG _
  have h5 : G^[5] g ≤ G^[6] g := addBound_9 hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b) := fun b => algOfSize (hx b) h0
  have hxi : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => algOfSize_7 hS hind (hx b)
  have logHeightLeNum : ∀ i b, AlgOfSize (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact algOfSize_26 hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, AlgOfSize (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (indepInProof_9 P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => algOfSize_7 hS hind (hu1 l)
  have hfam :
      ∀ j, (indepInProof_9 P T hind).FamImpl (G g) (fun i => P.aevalEqPolynomial j ((indepInProof_9 P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change AlgOfSize (G g) (P.x ∘ T) (P.aevalEqPolynomial j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using algOfSize_19 hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using algOfSize_19 hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, AlgOfSize (G^[2] g) (P.x ∘ T) (P.aevalEqPolynomial j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (indepInProof_9 P T hind) (G g) (P.aevalEqPolynomial j) (u l) (hfam j) (hu1 l)
  have hNormLeX : ∀ (I : Fin P.n → Fin t) i j,
      AlgOfSize (G^[3] g) (P.x ∘ T) (P.aevalEqPolynomial j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact algOfSize_26 hS hind (hdu j _) (hui _)
  have hjacImpl : ∀ I : Fin P.n → Fin t, AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet (u ∘ I)) :=
    fun I => (hS.2.1 (indepInProof_9 P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => hNormLeX I i j)
  have hAlgOfSizeIdentity_61 : ∀ I : Fin P.n → Fin t, AlgOfSize (G^[5] g) (P.x ∘ T) (P.matrixDet (u ∘ I))⁻¹ :=
    fun I => algOfSize_7 hS hind (hjacImpl I)
  have hform : ∀ j b, AlgOfSize (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (indepInProof_9 P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => logHeightLeNum i b)
      ⟨P.g j, 1, boundedDegree (hg j) (by omega), boundedDegreeMvPolynomial_2 _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have hAlgOfSizeIdentity_29 : ∀ j b, AlgOfSize (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => algOfSize_7 hS hind (hform j b)
  refine ⟨fun b => ⟨algOfSize (hx b) (by omega), algOfSize (hxi b) (by omega)⟩,
    fun i b => algOfSize (logHeightLeNum i b) (by omega),
    fun l => ⟨algOfSize (hu1 l) (by omega), algOfSize (hui l) (by omega)⟩,
    fun I I' => ⟨algOfSize (hjacImpl I) (by omega), algOfSize (hAlgOfSizeIdentity_61 I) (by omega), ?_⟩,
    fun j b => ⟨algOfSize (hform j b) (by omega),
      algOfSize (hAlgOfSizeIdentity_29 j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact algOfSize_26 hS hind (algOfSize (hjacImpl I') h4) (hAlgOfSizeIdentity_61 I)

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
