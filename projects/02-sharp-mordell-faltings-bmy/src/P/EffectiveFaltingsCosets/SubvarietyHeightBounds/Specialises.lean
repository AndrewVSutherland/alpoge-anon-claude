module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalIdentity_21 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aevalIdentity_812 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, aevalIdentity_21]

private theorem mvPolynomialIdentity_9 (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem arithmeticGt_8 {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : Arithmetic.AmpleCotangent.Tangent ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← mvPolynomialIdentity_9, h i, map_zero]⟩⟩

theorem aevalIdentity_35 {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have hAddLeN : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel hAddLeN] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace LogForms

theorem Point.repInProof (P : ω.Point L) : P.SrcCompatAevalIffTgtData P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem Point.SrcCompatAevalIffTgtData.lamNeZero {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) : x ≠ 0 := h.1
theorem Point.SrcCompatAevalIffTgtData.smul {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) {u : L} (hu : u ≠ 0) : P.SrcCompatAevalIffTgtData (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange {P : ω.Point L} {x y} (h : P.SrcCompatAevalIffTgtData x) (h' : P.SrcCompatAevalIffTgtData y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem Point.SrcCompatAevalIffTgtData.ext {P Q : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) (h' : Q.SrcCompatAevalIffTgtData x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem Point.SrcCompatAevalIffTgtData.interiorInProof {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) : Interior ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange (Point.repInProof P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem aevalIff_14 [Algebra E L] {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h (Point.repInProof P)
  rw [hx, aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem Point.SrcCompatAevalIffTgtData.aevalIffEval (hρ : Homogeneous ρ) {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (aevalIff_14 h he).1 (P.2.1 i)
theorem Point.existsPoint (hρ : Homogeneous ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : Interior ω.Λ x) : ∃ P : ω.Point L, P.SrcCompatAevalIffTgtData x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, aevalEqAlgebraMap_2 he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem Point.existsPointSmul (hρ : Homogeneous ρ) (P : ω.Point L) : ∃ o x, ω.AevalCondition o x ∧ P.SrcCompatAevalIffTgtData x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := Point.SrcCompatAevalIffTgtData.smul (Point.repInProof P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], Point.SrcCompatAevalIffTgtData.aevalIffEval hρ h⟩, h⟩
omit [Algebra k E] in
theorem Point.SrcCompatAevalIffTgtData.subringIffEval [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : Homogeneous σ)
    {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) : P.subringInProof_3 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => aevalIff_14 h (hσ i).choose_spec

private theorem valueEqLogValue (hρ : Homogeneous ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.AevalCondition o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value a o x D = logValue ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [aevalEqAlgebraMap_2 he, ho.2.2 i, mul_zero]
  have hyI : Interior ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (arithmeticGt_8 (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have hradImpl := ω.radial L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    aevalEqAlgebraMap_2 (ω.homogeneous a o l) u x
  simp only [logValue, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at hradImpl
  simp only [logValue, LogForms.value, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, hradImpl, mul_zero, add_zero]
  ring

theorem valueIdentity_21 (hρ : Homogeneous ρ) {P : ω.Point L} {x y o o'} (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y)
    (ho : ω.AevalCondition o x) (ho' : ω.AevalCondition o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value a o x D = ω.value a o' y D := by
  obtain ⟨u, hu, hyx⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hx hy
  rw [valueEqLogValue hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [logValue, LogForms.value, ho'.1, ho'.2.1]

theorem valueEqAeval (hρ : Homogeneous ρ) {o} {x : Fin (r + 1) → L} (ho : ω.AevalCondition o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.value a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [valueEqLogValue hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [logValue, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def Point.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.Point K) (p : ω.Point L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem Point.aevalEqZero_5 [Algebra E K] [Algebra E L] {P : ω.Point K} {p : ω.Point L} {ξ x b} (hP : P.SrcCompatAevalIffTgtData ξ)
    (hp : p.SrcCompatAevalIffTgtData x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.Specialises E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', logHeightLeFinrank⟩ := aevalIdentity_35 q b _ le_rfl
    rw [← logHeightLeFinrank L x hx]
    refine (aevalIff_14 hp hq').1 (h q' _ hq' ((aevalIff_14 hP hq').2 ?_))
    rw [logHeightLeFinrank K ξ hξ, hq]
  · intro h q e hq h0
    exact (aevalIff_14 hp hq).2 (h q ((aevalIff_14 hP hq).1 h0))

omit [Algebra k E] in
theorem Point.Specialises.lamNeZero [Algebra E K] [Algebra E L] {P : ω.Point K} {p : ω.Point L} {ξ x b}
    (h : P.Specialises E p) (hP : P.SrcCompatAevalIffTgtData ξ) (hp : p.SrcCompatAevalIffTgtData x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (aevalIff_14 hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((aevalIff_14 hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem Point.existsPoint_5 (hρ : Homogeneous ρ) (f : L →ₐ[k] L') {P : ω.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) :
    ∃ Q : ω.Point L', Q.SrcCompatAevalIffTgtData fun l => f (x l) := by
  refine Point.existsPoint hρ (fun i => ?_) ?_
  · rw [aevalIdentity_21, Point.SrcCompatAevalIffTgtData.aevalIffEval hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := Point.SrcCompatAevalIffTgtData.interiorInProof h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def Point.chartImpl (hρ : Homogeneous ρ) (P : ω.Point L) : Fin (r + 1) :=
  Classical.choose (Point.existsPointSmul hρ P)

def Point.arithmeticAbelianHeights_46 (hρ : Homogeneous ρ) (P : ω.Point L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (Point.existsPointSmul hρ P))

theorem Point.chartInProof_2 (hρ : Homogeneous ρ) (P : ω.Point L) :
    ω.AevalCondition (P.chartImpl hρ) (P.arithmeticAbelianHeights_46 hρ) ∧ P.SrcCompatAevalIffTgtData (P.arithmeticAbelianHeights_46 hρ) :=
  Classical.choose_spec (Classical.choose_spec (Point.existsPointSmul hρ P))

namespace GroupLaw
variable (G : ω.GroupLaw) (hρ : Homogeneous ρ)

def pointInProof_16 (hρ : Homogeneous ρ) (f : L →ₐ[k] L') (P : G.Point L) : G.Point L' :=
  Classical.choose (Point.existsPoint_5 hρ f (Point.repInProof P))

theorem pointGt (hρ : Homogeneous ρ) (f : L →ₐ[k] L') {P : G.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) :
    (pointInProof_16 G hρ f P).SrcCompatAevalIffTgtData fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange (Point.repInProof P) h
  have := Point.SrcCompatAevalIffTgtData.smul (Classical.choose_spec (Point.existsPoint_5 hρ f (Point.repInProof P)))
    ((map_ne_zero f).2 hu)
  have hfunImpl : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [hfunImpl]
  exact this

theorem pointIdentity_7 (hρ : Homogeneous ρ) (f : L →ₐ[k] L') (P Q : G.Point L) :
    pointInProof_16 G hρ f (P - Q) = pointInProof_16 G hρ f P - pointInProof_16 G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (Point.repInProof P) (Point.repInProof Q)
  have h1 := pointGt G hρ f (G.sound L P Q _ _ (Point.repInProof P) (Point.repInProof Q) j l hjl)
  have hNeInProof : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [aevalIdentity_812]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (pointInProof_16 G hρ f P) (pointInProof_16 G hρ f Q) _ _ (pointGt G hρ f (Point.repInProof P))
    (pointGt G hρ f (Point.repInProof Q)) j l hNeInProof
  simp only [aevalIdentity_812] at h2
  exact Point.SrcCompatAevalIffTgtData.ext h1 h2


def map (hρ : Homogeneous ρ) (f : L →ₐ[k] L') : G.Point L →+ G.Point L' :=
  AddMonoidHom.ofMapSub (G.pointInProof_16 hρ f) (G.pointIdentity_7 hρ f)
theorem pointGtHIdentityGt (f : L →ₐ[k] L') {P : G.Point L} {x} (h : P.SrcCompatAevalIffTgtData x) : (G.map hρ f P).SrcCompatAevalIffTgtData fun l => f (x l) :=
  pointGt G hρ f h
theorem hIdentity (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.Point L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  Point.SrcCompatAevalIffTgtData.ext (pointGtHIdentityGt G hρ f' (pointGtHIdentityGt G hρ f (Point.repInProof P))) (pointGtHIdentityGt G hρ (f'.comp f) (Point.repInProof P))
theorem injectiveRingHom (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := pointGtHIdentityGt G hρ f (Point.repInProof P)
  have h2 := pointGtHIdentityGt G hρ f (Point.repInProof Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h2 h1
  obtain ⟨o, -, ho⟩ := Point.SrcCompatAevalIffTgtData.interiorInProof (Point.repInProof Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact Point.SrcCompatAevalIffTgtData.ext (by rw [← hc]; exact Point.repInProof P) (Point.SrcCompatAevalIffTgtData.smul (Point.repInProof Q) hc0)
theorem powerSeriesIff_2 (f : L →ₐ[k] L') {P : G.Point L'} {x b} (h : P.SrcCompatAevalIffTgtData x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange (pointGtHIdentityGt G hρ f (Point.repInProof Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := Point.existsPoint (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← aevalIdentity_21, hxw, Point.SrcCompatAevalIffTgtData.aevalIffEval hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := Point.SrcCompatAevalIffTgtData.interiorInProof h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, Point.SrcCompatAevalIffTgtData.ext (pointGtHIdentityGt G hρ f hQ) (by rw [hxw]; exact h)⟩

def natDegreeIdentity (hρ : Homogeneous ρ) (a : Fin ω.g) (D : Derivation k L L) : G.Point L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.value a (P.chartImpl hρ) (P.arithmeticAbelianHeights_46 hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.chartInProof_2 hρ).2 (Q.chartInProof_2 hρ).2
      ((P - Q).chartInProof_2 hρ).2 (P.chartInProof_2 hρ).1 (Q.chartInProof_2 hρ).1
      ((P - Q).chartInProof_2 hρ).1 a D
theorem evalIdentity_11 (a : Fin ω.g) (D : Derivation k L L) {P : G.Point L} {o x} (h : P.SrcCompatAevalIffTgtData x) (ho : ω.AevalCondition o x) :
    G.natDegreeIdentity hρ a D P = ω.value a o x D :=
  valueIdentity_21 hρ (P.chartInProof_2 hρ).2 h (P.chartInProof_2 hρ).1 ho a D
theorem algebraMapIdentity_11 (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.Point L) : G.natDegreeIdentity hρ a D' (G.map hρ f P) = f (G.natDegreeIdentity hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := Point.existsPointSmul hρ P
  have hfo : ω.AevalCondition o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [aevalIdentity_21, ho.2.2 i, map_zero]⟩
  rw [evalIdentity_11 G hρ a D' (pointGtHIdentityGt G hρ f hx) hfo, evalIdentity_11 G hρ a D hx ho]
  simp only [LogForms.value, h, aevalIdentity_21, map_sum, map_mul]

theorem subGt_3 {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.Point K} {p q : G.Point L} (x y : Fin (r + 1) → A) (hP : P.SrcCompatAevalIffTgtData fun l => i (x l))
    (hQ : Q.SrcCompatAevalIffTgtData fun l => i (y l)) (hp : p.SrcCompatAevalIffTgtData fun l => φ (x l)) (hq : q.SrcCompatAevalIffTgtData fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).SrcCompatAevalIffTgtData (fun l => i (z l)) ∧ (p - q).SrcCompatAevalIffTgtData fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have hNeInProof : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [aevalIdentity_812]
      intro h0
      apply hjl
      rw [aevalIdentity_812, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l hNeInProof
    simp only [aevalIdentity_812] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [aevalIdentity_812] at this
    exact this

private theorem mvPolynomialEqAeval_5 {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aevalIdentity_21 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have hfunImpl : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [hfunImpl, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem toAlgHomSpecialises [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.Point K}
    {p : G.Point L} (h : P.Specialises E p) (c : G.Point E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).Specialises E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have hcKImpl := pointGtHIdentityGt G hρ (IsScalarTower.toAlgHom k E K) (Point.repInProof c)
  have hAlgebraMapLeT := pointGtHIdentityGt G hρ (IsScalarTower.toAlgHom k E L) (Point.repInProof c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := Point.existsPointSmul hρ p
  have hPb : P.1.rep b ≠ 0 :=
    Point.Specialises.lamNeZero h (Point.repInProof P) hpx (by rw [hxb]; exact one_ne_zero)
  have homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ((P.1.rep b)⁻¹ • P.1.rep) := Point.SrcCompatAevalIffTgtData.smul (Point.repInProof P) (inv_ne_zero hPb)
  have hS := (Point.aevalEqZero_5 homogeneousInProof_2 hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, analyticAtInProof, hjl⟩ := G.complete L p _ _ _ hpx hAlgebraMapLeT
  have hNeInProof : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j analyticAtInProof) ≠ 0 := by
    rw [← mvPolynomialEqAeval_5]
    intro h0
    exact hjl (by rw [← mvPolynomialEqAeval_5]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ homogeneousInProof_2 hcKImpl j analyticAtInProof hNeInProof
  have hpz := G.sound L p _ _ _ hpx hAlgebraMapLeT j analyticAtInProof hjl
  intro q e hq h0
  have h0Impl := (aevalIff_14 hPz hq).1 h0
  refine (aevalIff_14 hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [mvPolynomialEqAeval_5] using h0Impl)
  rw [aeval_bind₁] at this
  simpa only [mvPolynomialEqAeval_5] using this

end GroupLaw
end LogForms
end Corollaries.LogCotangent
