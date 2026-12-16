module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ComputableCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry SchemeToBaseSpecToBaseData

private theorem algebraMapIdentity_281 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : SchemeToBaseSpecToBaseData k}

private def PresheafStalkCondition_3 (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem PresheafStalkCondition_3.aevalIff {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    PresheafStalkCondition_3 x w 0 :=
  ⟨0, by simp⟩

private theorem PresheafStalkCondition_3.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : PresheafStalkCondition_3 x w ω₁) (h₂ : PresheafStalkCondition_3 x w ω₂) : PresheafStalkCondition_3 x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem PresheafStalkCondition_3.intermediateFieldGt {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : PresheafStalkCondition_3 x w ω₁) (h₂ : PresheafStalkCondition_3 x w ω₂) : PresheafStalkCondition_3 x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem PresheafStalkCondition_3.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : PresheafStalkCondition_3 x w ω) :
    PresheafStalkCondition_3 x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem kaehlerDifferential_2 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, PresheafStalkCondition_3 x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), RegAt x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    PresheafStalkCondition_3 x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact PresheafStalkCondition_3.aevalIff
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem kaehlerDifferentialAlgebraMap {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.chartImpl b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, PresheafStalkCondition_3 x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    PresheafStalkCondition_3 x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.chartImpl b).1 := (V.chartImpl b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      RegAt x p := fun p hp => (V.hChartIff b p).2 hp x hxb
  have hsecImpl : ∀ r : Γ(V.X, (V.chartImpl b).1), PresheafStalkCondition_3 x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine kaehlerDifferential_2 hg hadj ((V.hChartIff b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, algebraMapIdentity_281 hz hxb r⟩
  let : Algebra Γ(V.X, (V.chartImpl b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, hvImpl⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at hvImpl
  have hASImpl := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hvImpl
  rw [map_mul] at hASImpl hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← hASImpl, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((hsecImpl r).intermediateFieldGt ((hsecImpl s).smul a)).smul v

private theorem kaehlerDifferentialGt [NumberField k] (hRP : NumberFieldIsClosedCondition_2)
    (V : SchemeToBaseSpecToBaseData k) (D : V.X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D) (x' : V.X)
    (hclImpl : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        PresheafStalkCondition_3 x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, hrsp, hDU⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := hRP k V x' hclImpl n _ hrsp
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.hChartMembership x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.chartIffMvPolynomial b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.chartImpl b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, hDU, ?_⟩
  · exact (U.1.isOpen.inter (V.chartImpl b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have hxO : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine kaehlerDifferentialAlgebraMap hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (hxO i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, algebraMapIdentity_281 (hO i j) (hxO i j), algebraMapIdentity_281 hy hxU]

theorem existsHdiffIsClosed (scaleInProof_5 : OpensIsClosedCondition)
    (hRP : NumberFieldIsClosedCondition_2) {k : Type} [Field k] [NumberField k]
    (V : SchemeToBaseSpecToBaseData k) (D : V.X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D) :
    ∃ (t : ℕ) (u : Fin t → V.K), DimPresheafCondition D u := by
  choose U f J W isOpenInProof_31 hxW hWU hDU hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => kaehlerDifferentialGt hRP V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.chartImpl b).1 : Set V.X) := by
      ext x
      simpa using V.hChartMembership x
    rw [this]
    exact isCompact_iUnion fun b => (V.chartImpl b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', hclImpl⟩ := scaleInProof_5 k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', hclImpl⟩, hxx'.mem_open (isOpenInProof_31 _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W isOpenInProof_31 hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, hDU p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact algebraMapIdentity_281 (X := V.X) _ _ _

end Arithmetic.V.SchemeSetting
