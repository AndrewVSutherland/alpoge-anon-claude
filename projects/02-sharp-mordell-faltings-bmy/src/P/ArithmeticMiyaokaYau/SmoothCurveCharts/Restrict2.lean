import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Tangent
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.MatrixZMod

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.fibreProper
open hqAlgebraize MvPolynomial SmoothCurve
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S] {m : ℕ}

section
variable (P : Algebra.Presentation A S (Fin (m + 2)) (Fin m))

def algebraMapLeMul (p q : MvPolynomial (Fin (m + 2)) A) : Matrix (Fin (m + 2)) (Fin (m + 2)) S := .of fun i j =>
  aeval P.val (pderiv j (Fin.cons (α := fun _ => _) p (Fin.cons (α := fun _ => _) q P.relation) i))

theorem aevalMvPolynomial_20 (p q : MvPolynomial (Fin (m + 2)) A) :
    aeval P.val (jacobianWith (Fin.cons (α := fun _ => _) q P.relation) p) = (algebraMapLeMul P p q).det :=
  AlgHom.map_det _ _

theorem row {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι S) (i : ι) :
    ∃ c : ι → S, ∀ b : ι → S, (M.updateRow i b).det = ∑ j, b j • c j := by
  refine ⟨fun j => Matrix.cramer Mᵀ (fun i => if j = i then 1 else 0) i, fun b => ?_⟩
  rw [← Matrix.cramer_transpose_apply, LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  simp only [Pi.smul_apply]

theorem aevalIdentity_474 (p q : MvPolynomial (Fin (m + 2)) A) : (algebraMapLeMul P p q 0 = fun j => aeval P.val (pderiv j p)) ∧
    (algebraMapLeMul P p q (Fin.succ 0) = fun j => aeval P.val (pderiv j q)) ∧
      ∀ i : Fin m, algebraMapLeMul P p q i.succ.succ = fun j => aeval P.val (pderiv j (P.relation i)) := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, fun i => funext fun j => ?_⟩ <;>
    simp only [algebraMapLeMul, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]

theorem updateRowIdentity_7 (p q : MvPolynomial (Fin (m + 2)) A) :
    algebraMapLeMul P p q = (algebraMapLeMul P p 0).updateRow (Fin.succ 0) fun j => aeval P.val (pderiv j q) := by
  refine funext fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · exact (aevalIdentity_474 P p q).1.trans ((Matrix.updateRow_ne (Fin.succ_ne_zero _).symm).trans (aevalIdentity_474 P p 0).1).symm
  · exact (aevalIdentity_474 P p q).2.1.trans Matrix.updateRow_self.symm
  · exact ((aevalIdentity_474 P p q).2.2 i).trans ((Matrix.updateRow_ne
      ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))).trans ((aevalIdentity_474 P p 0).2.2 i)).symm

theorem mLeLog (p : MvPolynomial (Fin (m + 2)) A) :
    ∃ E : Derivation A S S, E (aeval P.val p) = 0 ∧ ∀ q, E (aeval P.val q) = (algebraMapLeMul P p q).det := by
  obtain ⟨c, hc⟩ := row (algebraMapLeMul P p 0) (Fin.succ 0)
  have e : ∀ q, ∑ j, aeval P.val (pderiv j q) • c j = (algebraMapLeMul P p q).det := fun q =>
    (hc _).symm.trans (congrArg Matrix.det (updateRowIdentity_7 P p q)).symm
  have z1Impl : ∀ i, (algebraMapLeMul P p (P.relation i)).det = 0 := fun i =>
    Matrix.det_zero_of_row_eq ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))
      (((aevalIdentity_474 P p _).2.2 i).trans (aevalIdentity_474 P p _).2.1.symm)
  have z2Impl : (algebraMapLeMul P p p).det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero 0) ((aevalIdentity_474 P p p).2.1.trans (aevalIdentity_474 P p p).1.symm)
  obtain ⟨E, hE⟩ := hasDerivAtGtAeval_2 (aeval P.val) (fun x => ⟨P.σ x, P.aeval_val_σ x⟩) _
    (P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val) c (by
      rintro _ ⟨i, rfl⟩
      rw [e, z1Impl])
  exact ⟨E, (hE p).trans ((e p).trans z2Impl), fun q => (hE q).trans (e q)⟩

theorem algebraMapNeZero_32 {K : Type} [Field K] [Algebra S K] [Algebra A K] [IsScalarTower A S K] (p q : MvPolynomial (Fin (m + 2)) A)
    (h : ∀ D : Derivation A S K, D (aeval P.val p) = 0 → D (aeval P.val q) = 0 → D = 0) :
    algebraMap S K (algebraMapLeMul P p q).det ≠ 0 := by
  rw [RingHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨c, h1, h2⟩
  have h3 : ∀ i, ∑ j, algebraMapLeMul P p q i j • c j = 0 := fun i => by
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def] using congrFun h2 i
  obtain ⟨D, hD⟩ := hasDerivAtGtAeval_2 (aeval P.val) (fun x => ⟨P.σ x, P.aeval_val_σ x⟩) _
    (P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val) c fun r ⟨i, hi⟩ => hi ▸ h3 i.succ.succ
  refine h1 (funext fun j => ?_)
  have := hD (X j)
  rw [h D ((hD p).trans (h3 0)) ((hD q).trans (h3 1))] at this
  simpa [pderiv_X, Pi.single_apply, apply_ite, ite_smul] using this.symm

theorem idealIdentity_8 (hW : PresentationDerivationCondition_2) (F : S) : ∃ δ : Derivation A (S ⧸ Ideal.span {F}) (S ⧸ Ideal.span {F}),
    IsDualising δ ∧ ∀ p, δ (Ideal.Quotient.mk _ (aeval P.val p)) = Ideal.Quotient.mk _ (algebraMapLeMul P p (P.σ F)).det := by
  let v : Fin (m + 2) → S ⧸ Ideal.span {F} := fun i => Ideal.Quotient.mk _ (P.val i)
  have hvImpl : ∀ p : MvPolynomial _ A, aeval v p = Ideal.Quotient.mk _ (aeval P.val p) := fun p =>
    (comp_aeval_apply P.val (Ideal.Quotient.mkₐ A (Ideal.span {F})) p).symm
  have hs : Function.Surjective (aeval (R := A) v) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨P.σ z, by rw [hvImpl, P.aeval_val_σ]⟩
  let P' : Algebra.Presentation A (S ⧸ Ideal.span {F}) (Fin (m + 2)) (Fin (m + 1)) :=
    { toGenerators := Algebra.Generators.ofSurjective v hs
      relation := Fin.cons (α := fun _ => _) (P.σ F) P.relation
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_eq_ker_aeval_val, Fin.range_cons, Ideal.span_insert,
          P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val]
        ext p
        change _ ↔ aeval v p = 0
        rw [hvImpl, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', Ideal.mem_span_singleton_sup]
        constructor
        · rintro ⟨a, b, hb, rfl⟩
          exact ⟨aeval P.val a, by rw [map_add, map_mul, P.aeval_val_σ, show aeval P.val b = 0 from hb, add_zero]⟩
        · rintro ⟨a, ha⟩
          refine ⟨P.σ a, p - P.σ a * P.σ F, ?_, by ring⟩
          rw [RingHom.mem_ker, map_sub, map_mul, P.aeval_val_σ, P.aeval_val_σ, ha, sub_self] }
  obtain ⟨δ, hδ⟩ := (hW A _).1 (m + 1) P'
  exact ⟨δ, ⟨m + 1, P', hδ⟩, fun p => by rw [← aevalMvPolynomial_20, ← hvImpl, ← hvImpl]; exact hδ p⟩

end

theorem hypersurfaceImpl (hW : PresentationDerivationCondition_2) {K : Type} [Field K] [Algebra S K] [Algebra A K] [IsScalarTower A S K]
    (g : MvPolynomial (Fin 2) A →ₐ[A] S) (hg : g.toRingHom.Etale) (F : S) :
    ∃ (δ : Derivation A (S ⧸ Ideal.span {F}) (S ⧸ Ideal.span {F})) (E E' : Derivation A S S), IsDualising δ ∧
      Ideal.Quotient.mk _ (E F) ∈ Set.range δ ∧ Ideal.Quotient.mk _ (E' F) ∈ Set.range δ ∧ E (g (X 0)) = 0 ∧
      E' (g (X 1)) = 0 ∧ algebraMap S K (E (g (X 1))) ≠ 0 ∧ algebraMap S K (E' (g (X 0))) ≠ 0 ∧
        ((∀ D : Derivation A S S, algebraMap S K (D F) = 0) → ∀ s, ∃ t, algebraMap S K t = 0 ∧
          δ (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ t) := by
  have h0 := fun D : Derivation A S K => pEqZero_3 g hg.formallyUnramified D
  simp only [Fin.forall_fin_two] at h0
  algebraize [g.toRingHom]
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp ‹_›
  obtain ⟨ι, σ, _, _, Q, hQ⟩ := Algebra.IsStandardSmoothOfRelativeDimension.trans 2 0 A (MvPolynomial (Fin 2) A) S
  have hc : Nat.card ι = Nat.card σ + 2 := by
    rw [Algebra.Presentation.dimension] at hQ
    omega
  let P := Q.toPresentation.reindex (Finite.equivFinOfCardEq hc).symm (Finite.equivFin σ).symm
  obtain ⟨δ, h1, h2⟩ := idealIdentity_8 P hW F
  choose E h3 h4 using fun s => mLeLog P (P.σ s)
  have h5 : ∀ s t, E s t = (algebraMapLeMul P (P.σ s) (P.σ t)).det := fun s t => by rw [← h4, P.aeval_val_σ]
  have h6Impl : ∀ s, δ (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (E s F) := fun s => by rw [h5, ← h2, P.aeval_val_σ]
  simp only [P.aeval_val_σ] at h3
  refine ⟨δ, E _, E _, h1, ⟨_, h6Impl _⟩, ⟨_, h6Impl _⟩, h3 _, h3 _, ?_, ?_, fun h s => ⟨_, h _, h6Impl s⟩⟩ <;> rw [h5] <;>
    refine algebraMapNeZero_32 P _ _ fun D a b => ?_ <;> rw [P.aeval_val_σ] at a b
  exacts [h0 D ⟨a, b⟩, h0 D ⟨b, a⟩]

theorem dEqZero_15 {k T K : Type} [CommRing k] [CommRing T] [Field K] [Algebra k T] [Algebra T K] [Algebra k K]
    [IsScalarTower k T K] (x y c s t : T) (hx : algebraMap T K x = 0) (hy : algebraMap T K y = 0)
    (hc : algebraMap T K c ≠ 0) (h : ∀ D : Derivation k T K, D x = 0 → D y = 0 → D = 0) (E E' : Derivation k T T)
    (h1 : E s = 0) (h2 : E' t = 0) (h3 : algebraMap T K (E t) ≠ 0) (h4 : algebraMap T K (E' s) ≠ 0)
    (D : Derivation k T K) (h5 : D (E (c * (x * y))) = 0) (h6Impl : D (E' (c * (x * y))) = 0) : D = 0 := by
  have e : ∀ E : Derivation k T T, D (E (c * (x * y))) = 0 →
      D x * algebraMap T K (E y) + D y * algebraMap T K (E x) = 0 := fun E hE => by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, Algebra.smul_def, map_mul, hx, hy] at hE
    exact mul_left_cancel₀ hc (by linear_combination hE)
  have e1 := e E h5
  have e2 := e E' h6Impl
  have key : ∀ a b : K, a * algebraMap T K (E x) + b * algebraMap T K (E' x) = 0 →
      a * algebraMap T K (E y) + b * algebraMap T K (E' y) = 0 → a = 0 ∧ b = 0 := fun a b ha hb => by
    have := h (a • (Algebra.linearMap T K).compDer E + b • (Algebra.linearMap T K).compDer E') ha hb
    exact ⟨by simpa [h2, h3] using congr($this t), by simpa [h1, h4] using congr($this s)⟩
  have main : ∀ d : K, d * (algebraMap T K (E x) * algebraMap T K (E' y) -
      algebraMap T K (E y) * algebraMap T K (E' x)) = 0 → d = 0 := fun d hd =>
    (key d 0 (by linear_combination -(key (d * algebraMap T K (E' x)) (-d * algebraMap T K (E x)) (by ring)
      (by linear_combination -hd)).2) (by linear_combination -(key (d * algebraMap T K (E' y))
        (-d * algebraMap T K (E y)) (by linear_combination hd) (by ring)).2)).1
  exact h D (main _ (by linear_combination algebraMap T K (E x) * e2 - algebraMap T K (E' x) * e1))
    (main _ (by linear_combination algebraMap T K (E' y) * e1 - algebraMap T K (E y) * e2))

theorem restrictImpl_2 (hW : PresentationDerivationCondition_2) (A' S' : Type) [CommRing A'] [CommRing S'] [Algebra A A'] [Algebra A' S']
    [Algebra S S'] [Algebra A S'] [IsScalarTower A A' S'] [IsScalarTower A S S'] (a : A) (b : S)
    [IsLocalization.Away a A'] [IsLocalization.Away b S'] (δ : Derivation A S S) (hδ : IsDualising δ)
    (h : ∀ w : Ω[(S ⧸ Ideal.span (Set.range δ))⁄A], Ideal.Quotient.mk (Ideal.span (Set.range δ)) b • w = 0) :
    ∃ δ' : Derivation A' S' S', IsDualising δ' ∧ IsNodal δ' := by
  obtain ⟨δ', h1, h2⟩ := hUHV.algebraMapIdentity_102 A' hW (B' := S') a b
    (fun x => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]) δ hδ
  refine ⟨δ', h1, ?_⟩
  have hb : IsUnit (algebraMap S S' b) := IsLocalization.Away.algebraMap_isUnit b
  let J := Ideal.span (Set.range δ)
  let J' := Ideal.span (Set.range δ')
  let χ : S ⧸ J →+* S' ⧸ J' := Ideal.quotientMap J' (algebraMap S S') (Ideal.span_le.mpr (by
    rintro _ ⟨x, rfl⟩
    exact (J'.unit_mul_mem_iff_mem hb.neg).mp (h2 x ▸ Ideal.subset_span ⟨_, rfl⟩)))
  algebraize [χ]
  have : IsScalarTower S (S ⧸ J) (S' ⧸ J') := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (S ⧸ J) (S' ⧸ J') := .of_algebraMap_eq fun x =>
    congrArg (Ideal.Quotient.mk J') (IsScalarTower.algebraMap_apply A S S' x)
  have : Algebra.FormallyUnramified S S' := .of_isLocalization (.powers b)
  have : Algebra.FormallyUnramified S (S' ⧸ J') := .comp S S' _
  have : Algebra.FormallyUnramified (S ⧸ J) (S' ⧸ J') := .of_restrictScalars S _ _
  have hD : KaehlerDifferential.D A (S' ⧸ J') = 0 := valueEqZero_51 (S ⧸ J) _ fun s => by
    have := congrArg (KaehlerDifferential.map A A (S ⧸ J) (S' ⧸ J')) (h (KaehlerDifferential.D A _ s))
    rw [map_smul, map_zero, KaehlerDifferential.map_D, ← algebraMap_smul (S' ⧸ J')] at this
    exact (hb.map (Ideal.Quotient.mk J')).smul_eq_zero.mp this
  have : Algebra.FormallyUnramified A (S' ⧸ J') := ⟨subsingleton_of_forall_eq 0 fun w => by
    have := KaehlerDifferential.span_range_derivation A (S' ⧸ J')
    exact (Submodule.span_le (p := ⊥)).mpr (by rintro _ ⟨x, rfl⟩; simp [hD]) (this.ge trivial)⟩
  exact .of_restrictScalars A A' _

theorem localizationAwayMap {B B' : Type} [CommRing B] [CommRing B'] [Algebra S B] [Algebra B B'] [Algebra S B'] [IsScalarTower S B B']
    (hs : Function.Surjective (algebraMap S B)) (s : S) (h : ∀ G, algebraMap S B G = 0 → s * G = 0)
    [IsLocalization.Away (algebraMap S B s) B'] : IsLocalization.Away s B' := by
  have e := IsScalarTower.algebraMap_apply S B B'
  refine .mk s (e s ▸ IsLocalization.Away.algebraMap_isUnit _) (fun z => ?_) fun a b hab => ?_
  · obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (algebraMap S B s) z
    obtain ⟨x, rfl⟩ := hs x
    exact ⟨n, x, by rw [e, e, hx]⟩
  · rw [e, e] at hab
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (algebraMap S B s) hab
    have := h (s ^ n * a - s ^ n * b) (by simp [hn])
    exact ⟨n + 1, by linear_combination this⟩

end Arithmetic.Parshin.SchemeSetting.fibreProper
