module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory

universe u

private lemma regAtGenericPoint {X : Scheme.{u}} [IsIntegral X] (y : X.functionField) :
    RegAt (genericPoint X) y := by
  refine ⟨y, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom y = y
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

private lemma fromSpecMemU {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma regAtIffAsIdeal {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    RegAt (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal,
        X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := fromSpecMemU hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma rangeIffRegAt {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, RegAt x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra hNeInProof
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hNeInProof
      obtain ⟨s, hs, hsy⟩ := (regAtIffAsIdeal hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (fromSpecMemU hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

theorem isAffineOpenChart : PrimeSpectrumAdjoinCondition := by
  intro k _ V b q
  have hU : IsAffineOpen (V.chartImpl b).1 := (V.chartImpl b).2
  have hgen : genericPoint V.X ∈ (V.chartImpl b).1 :=
    (V.chartIffMvPolynomial b _).2 fun _ ↦ regAtGenericPoint _
  have : Nonempty (V.chartImpl b).1 := ⟨⟨_, hgen⟩⟩
  have hrange : ∀ y : V.K, y ∈ Set.range (V.X.germToFunctionField (V.chartImpl b).1) ↔
      y ∈ Algebra.adjoin k (Set.range fun i ↦ V.coord i / V.coord b) :=
    fun y ↦ (rangeIffRegAt hU y).trans (V.hChartIff b y)
  let ψ : Γ(V.X, (V.chartImpl b).1) →+*
      Algebra.adjoin k (Set.range fun i ↦ V.coord i / V.coord b) :=
    (V.X.germToFunctionField (V.chartImpl b).1).hom.codRestrict _ fun f ↦ (hrange _).1 ⟨f, rfl⟩
  let p : PrimeSpectrum Γ(V.X, (V.chartImpl b).1) := ⟨q.asIdeal.comap ψ, inferInstance⟩
  refine ⟨hU.fromSpec p, fromSpecMemU hU p, fun y ↦ ?_⟩
  rw [regAtIffAsIdeal hU p y]
  constructor
  · rintro ⟨s, hs, hsy⟩
    obtain ⟨t, ht⟩ := (hrange s).2 s.2
    have hψ : ψ t = s := Subtype.ext ht
    refine ⟨t, fun h ↦ hs (by rw [← hψ]; exact Ideal.mem_comap.1 h), ?_⟩
    rw [show V.X.germToFunctionField (V.chartImpl b).1 t = (s : V.K) from ht]
    exact (hrange _).2 hsy
  · rintro ⟨t, ht, intermediateFieldAdjoin_54⟩
    exact ⟨ψ t, fun h ↦ ht (Ideal.mem_comap.2 h), (hrange _).1 intermediateFieldAdjoin_54⟩

end Arithmetic.V.SchemeSetting
