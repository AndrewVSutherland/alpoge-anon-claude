import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolutionTheory

/-! The certificates `PrincipalizationCertificate` and `OrderCertificate` were a mutual pair of inductive predicates three of
whose rules (`localize`, `localizeImpl`, `sizeBound`) take a family of sub-certificates indexed by the
points of a scheme: reflexive inductive types, which some independent kernels do not support.
They are defined here instead as the least pair of predicates closed under the same eight rules
(impredicative encoding). The rules and the recursor are theorems with the names and types the
inductive declarations generated, so the rest of the development is unchanged. -/

/-- The common shape of the two certificate predicates. -/
abbrev PrincipalizationCertificate.Pred (k : Type u) [Field k] : Type (u + 1) :=
  ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop

/-- `C₁, C₂` are closed under the eight rules defining `PrincipalizationCertificate` and `OrderCertificate`. -/
structure PrincipalizationCertificate.Closed {k : Type u} [Field k] (C₁ C₂ : PrincipalizationCertificate.Pred k) : Prop where
  r_memoryImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem),
      C₁ W p I m Mem Z
  r_largeImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m),
      C₁ W p I m Mem Z
  r_toOrder : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (hmuImpl : m ≤ μ)
      (hZImpl : (Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ)
      (hcert : C₂ W p N μ Mem Z),
      C₁ W p I m Mem Z
  r_localize : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hcert : ∀ (z : ↥W) (hz : z ∈ Z.support),
        C₁ (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)),
      C₁ W p I m Mem Z
  s_memoryImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem),
      C₂ W p N μ Mem Z
  s_largeImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hmuImpl : 2 ≤ μ),
      C₂ W p N μ Mem Z
  s_localizeImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hcert : ∀ (z : ↥W) (hz : z ∈ Z.support),
        C₂ (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)),
      C₂ W p N μ Mem Z
  s_sizeBound : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsSmoothDivisor ((U z hz).ι ≫ p) (H z hz))
      (hNsubH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (hZH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (hJnone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (hJcomp : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl → NonzeroOnComponents JzImpl)
      (hJloc : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            JzImpl.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (hJcert : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl →
        C₁ (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) JzImpl μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)),
      C₂ W p N μ Mem Z

def PrincipalizationCertificate {k : Type u} [Field k] : ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop :=
  fun W p I m Mem Z => ∀ C₁ C₂ : PrincipalizationCertificate.Pred k, PrincipalizationCertificate.Closed C₁ C₂ → C₁ W p I m Mem Z

def OrderCertificate {k : Type u} [Field k] : ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop :=
  fun W p N μ Mem Z => ∀ C₁ C₂ : PrincipalizationCertificate.Pred k, PrincipalizationCertificate.Closed C₁ C₂ → C₂ W p N μ Mem Z

theorem PrincipalizationCertificate.memoryImpl {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      PrincipalizationCertificate W p I m Mem Z :=
  fun C₁ C₂ hC => hC.r_memoryImpl h

theorem PrincipalizationCertificate.largeImpl {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m) :
      PrincipalizationCertificate W p I m Mem Z :=
  fun C₁ C₂ hC => hC.r_largeImpl hm

theorem PrincipalizationCertificate.toOrder {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (hmuImpl : m ≤ μ)
      (hZImpl : (Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ)
      (hcert : OrderCertificate W p N μ Mem Z) :
      PrincipalizationCertificate W p I m Mem Z :=
  fun C₁ C₂ hC => hC.r_toOrder M N μ hI hM hmuImpl hZImpl (hcert C₁ C₂ hC)

theorem PrincipalizationCertificate.localize {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hcert : ∀ (z : ↥W) (hz : z ∈ Z.support),
        PrincipalizationCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      PrincipalizationCertificate W p I m Mem Z :=
  fun C₁ C₂ hC => hC.r_localize U hU (fun z hz => hcert z hz C₁ C₂ hC)

theorem OrderCertificate.memoryImpl {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      OrderCertificate W p N μ Mem Z :=
  fun C₁ C₂ hC => hC.s_memoryImpl h

theorem OrderCertificate.largeImpl {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hmuImpl : 2 ≤ μ) :
      OrderCertificate W p N μ Mem Z :=
  fun C₁ C₂ hC => hC.s_largeImpl hmuImpl

theorem OrderCertificate.localizeImpl {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hcert : ∀ (z : ↥W) (hz : z ∈ Z.support),
        OrderCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      OrderCertificate W p N μ Mem Z :=
  fun C₁ C₂ hC => hC.s_localizeImpl U hU (fun z hz => hcert z hz C₁ C₂ hC)

theorem OrderCertificate.sizeBound {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsSmoothDivisor ((U z hz).ι ≫ p) (H z hz))
      (hNsubH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (hZH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (hJnone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (hJcomp : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl → NonzeroOnComponents JzImpl)
      (hJloc : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            JzImpl.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (hJcert : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl →
        PrincipalizationCertificate (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) JzImpl μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
      OrderCertificate W p N μ Mem Z :=
  fun C₁ C₂ hC => hC.s_sizeBound U hU H hH hNsubH hZH J hJnone hJcomp hJloc (fun z hz JzImpl a => hJcert z hz JzImpl a C₁ C₂ hC)

section rec

variable {k : Type u} [Field k]
  {motive_1 : ∀ (W : Scheme.{u}) (a : W ⟶ Spec (CommRingCat.of k)) (a_1 : W.IdealSheafData) (a_2 : ℕ) (a_3 : Set ↥W)
      (a_4 : W.IdealSheafData), PrincipalizationCertificate W a a_1 a_2 a_3 a_4 → Prop}
  {motive_2 : ∀ (W : Scheme.{u}) (a : W ⟶ Spec (CommRingCat.of k)) (a_1 : W.IdealSheafData) (a_2 : ℕ) (a_3 : Set ↥W)
      (a_4 : W.IdealSheafData), OrderCertificate W a a_1 a_2 a_3 a_4 → Prop}
variable (r_memoryImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem),
      motive_1 W p I m Mem Z (PrincipalizationCertificate.memoryImpl h))
variable (r_largeImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m),
      motive_1 W p I m Mem Z (PrincipalizationCertificate.largeImpl hm))
variable (r_toOrder : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (hmuImpl : m ≤ μ)
      (hZImpl : (Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ)
      (hcert : OrderCertificate W p N μ Mem Z),
      motive_2 W p N μ Mem Z hcert →
      motive_1 W p I m Mem Z (PrincipalizationCertificate.toOrder M N μ hI hM hmuImpl hZImpl hcert))
variable (r_localize : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hcert : ∀ (z : ↥W) (hz : z ∈ Z.support),
        PrincipalizationCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)),
      (∀ (z : ↥W) (hz : z ∈ Z.support), motive_1 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)
          (hcert z hz)) →
      motive_1 W p I m Mem Z (PrincipalizationCertificate.localize U hU hcert))
variable (s_memoryImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem),
      motive_2 W p N μ Mem Z (OrderCertificate.memoryImpl h))
variable (s_largeImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hmuImpl : 2 ≤ μ),
      motive_2 W p N μ Mem Z (OrderCertificate.largeImpl hmuImpl))
variable (s_localizeImpl : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hcert : ∀ (z : ↥W) (hz : z ∈ Z.support),
        OrderCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)),
      (∀ (z : ↥W) (hz : z ∈ Z.support), motive_2 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)
          (hcert z hz)) →
      motive_2 W p N μ Mem Z (OrderCertificate.localizeImpl U hU hcert))
variable (s_sizeBound : ∀ {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsSmoothDivisor ((U z hz).ι ≫ p) (H z hz))
      (hNsubH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (hZH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (hJnone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (hJcomp : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl → NonzeroOnComponents JzImpl)
      (hJloc : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            JzImpl.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (hJcert : ∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData),
        J z hz = some JzImpl →
        PrincipalizationCertificate (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) JzImpl μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)),
      (∀ (z : ↥W) (hz : z ∈ Z.support) (JzImpl : (H z hz).subscheme.IdealSheafData)
          (a : J z hz = some JzImpl), motive_1 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) JzImpl μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)
          (hJcert z hz JzImpl a)) →
      motive_2 W p N μ Mem Z (OrderCertificate.sizeBound U hU H hH hNsubH hZH J hJnone hJcomp hJloc hJcert))
include r_memoryImpl r_largeImpl r_toOrder r_localize s_memoryImpl s_largeImpl s_localizeImpl s_sizeBound

/-- The predicates "some certificate satisfies the motive" are closed under the eight rules. -/
theorem PrincipalizationCertificate.closed_exists :
    PrincipalizationCertificate.Closed (fun W p I m Mem Z => ∃ h, motive_1 W p I m Mem Z h)
      (fun W p N μ Mem Z => ∃ h, motive_2 W p N μ Mem Z h) where
  r_memoryImpl h := ⟨_, r_memoryImpl h⟩
  r_largeImpl hm := ⟨_, r_largeImpl hm⟩
  r_toOrder M N μ hI hM hmuImpl hZImpl hcert :=
    ⟨_, r_toOrder M N μ hI hM hmuImpl hZImpl hcert.fst hcert.snd⟩
  r_localize U hU hcert :=
    ⟨_, r_localize U hU (fun z hz => (hcert z hz).fst) (fun z hz => (hcert z hz).snd)⟩
  s_memoryImpl h := ⟨_, s_memoryImpl h⟩
  s_largeImpl hmuImpl := ⟨_, s_largeImpl hmuImpl⟩
  s_localizeImpl U hU hcert :=
    ⟨_, s_localizeImpl U hU (fun z hz => (hcert z hz).fst) (fun z hz => (hcert z hz).snd)⟩
  s_sizeBound U hU H hH hNsubH hZH J hJnone hJcomp hJloc hJcert :=
    ⟨_, s_sizeBound U hU H hH hNsubH hZH J hJnone hJcomp hJloc
      (fun z hz JzImpl a => (hJcert z hz JzImpl a).fst)
      (fun z hz JzImpl a => (hJcert z hz JzImpl a).snd)⟩

/-- The recursor of `PrincipalizationCertificate`, with the type the inductive declaration generated. -/
theorem PrincipalizationCertificate.rec {W : Scheme.{u}} {a : W ⟶ Spec (CommRingCat.of k)} {a_1 : W.IdealSheafData} {a_2 : ℕ}
    {a_3 : Set ↥W} {a_4 : W.IdealSheafData} (t : PrincipalizationCertificate W a a_1 a_2 a_3 a_4) :
    motive_1 W a a_1 a_2 a_3 a_4 t :=
  (t _ _ (PrincipalizationCertificate.closed_exists r_memoryImpl r_largeImpl r_toOrder r_localize s_memoryImpl s_largeImpl s_localizeImpl s_sizeBound)).snd

/-- The recursor of `OrderCertificate`, with the type the inductive declaration generated. -/
theorem OrderCertificate.rec {W : Scheme.{u}} {a : W ⟶ Spec (CommRingCat.of k)} {a_1 : W.IdealSheafData} {a_2 : ℕ}
    {a_3 : Set ↥W} {a_4 : W.IdealSheafData} (t : OrderCertificate W a a_1 a_2 a_3 a_4) :
    motive_2 W a a_1 a_2 a_3 a_4 t :=
  (t _ _ (PrincipalizationCertificate.closed_exists r_memoryImpl r_largeImpl r_toOrder r_localize s_memoryImpl s_largeImpl s_localizeImpl s_sizeBound)).snd

end rec

theorem PrincipalizationCertificate.of_two_le_2 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    PrincipalizationCertificate W p I m Mem Z :=
  PrincipalizationCertificate.memoryImpl h

theorem PrincipalizationCertificate.of_two_le {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) :
    PrincipalizationCertificate W p I m Mem Z :=
  PrincipalizationCertificate.largeImpl hm

theorem OrderCertificate.of_two_le_2 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    OrderCertificate W p N μ Mem Z :=
  OrderCertificate.memoryImpl h

theorem OrderCertificate.of_two_le {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hmuImpl : 2 ≤ μ) :
    OrderCertificate W p N μ Mem Z :=
  OrderCertificate.largeImpl hmuImpl

end FunctorialResolutionTheory
