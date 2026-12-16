import Statements.LangSilvermanConjecture
import P.EffectiveAbelianVarieties.LangSilvermanBound.OverGround

noncomputable section
namespace LangSilvermanConjectureProof

open NumberField

theorem definitions_agree :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @_root_.Arithmetic.AbelianHeights.placeOrder ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @_root_.Arithmetic.AbelianHeights.IsAbovePlace ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @_root_.Arithmetic.AbelianHeights.normalizedLogAbs ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @_root_.Arithmetic.AbelianHeights.InLogLattice ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @_root_.Arithmetic.AbelianHeights.AbelianVariety.specOver ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @_root_.Arithmetic.AbelianHeights.AbelianVariety.sectionValue ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.Arithmetic.AbelianHeights.IsCompositum ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.Arithmetic.AbelianHeights.Neron.RegularOn ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.Arithmetic.AbelianHeights.Neron.IsSmoothPlace ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.Arithmetic.AbelianHeights.Neron.smoothMultipliers ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.Arithmetic.AbelianHeights.Neron.Eventually ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @_root_.CanonicalHeights.Ground :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def langSilvermanConjectureArithmetic {F : Type} [Field F] (A : _root_.Arithmetic.AbelianHeights.AbelianVariety F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, langSilvermanConjectureArithmetic (toA A) = A) ∧ ∀ A : _root_.Arithmetic.AbelianHeights.AbelianVariety F, toA (langSilvermanConjectureArithmetic A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : _root_.CanonicalHeights.Ground} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.Arithmetic.AbelianHeights.TopFormModel K (toA A).functionField (toA A).dim where
  ring := ω.ring
  ring_fg := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : _root_.Arithmetic.AbelianHeights.TopFormModel K (toA A).functionField (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : _root_.Arithmetic.AbelianHeights.Neron.SmoothModel (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.quasiCompact
  generic := 𝒩.generic
  isPullback := 𝒩.isPullback

def langSilvermanConjectureArithmetic_2 (𝒩 : _root_.Arithmetic.AbelianHeights.Neron.SmoothModel (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.quasiCompact
  generic := 𝒩.generic
  isPullback := 𝒩.isPullback

def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : _root_.CanonicalHeights.Embedding (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def langSilvermanConjectureCanonical (c : _root_.CanonicalHeights.Embedding (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

set_option maxHeartbeats 1000000 in
theorem langSilvermanConjectureIffRoot_4 [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ _root_.CanonicalHeights.Below (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (langSilvermanConjectureArithmetic_2 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem langSilvermanConjectureIffRoot_3 [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ _root_.CanonicalHeights.Poly.Over (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (langSilvermanConjectureArithmetic_2 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem langSilvermanConjectureIffRoot_2 : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ _root_.CanonicalHeights.Poly.LangSilverman :=
  ⟨fun h K _ A m c hd P hP => (langSilvermanConjectureIffRoot_4 (langSilvermanConjectureArithmetic A) _).1 (h K (langSilvermanConjectureArithmetic A) m (langSilvermanConjectureCanonical (A := langSilvermanConjectureArithmetic A) c) hd P hP),
    fun h K _ A m c hd P hP => (langSilvermanConjectureIffRoot_4 A _).2 (h K (toA A) m (toE c) hd P hP)⟩

set_option maxHeartbeats 1000000 in
theorem langSilvermanConjectureIffRoot_5 : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ _root_.CanonicalHeights.Poly.OverGround :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (langSilvermanConjectureIffRoot_3 (langSilvermanConjectureArithmetic A) _).1 ((h K (langSilvermanConjectureArithmetic A) m (langSilvermanConjectureCanonical (A := langSilvermanConjectureArithmetic A) c) hd).1 P hP),
        fun t ht => (langSilvermanConjectureIffRoot_3 (langSilvermanConjectureArithmetic A) _).1 ((h K (langSilvermanConjectureArithmetic A) m (langSilvermanConjectureCanonical (A := langSilvermanConjectureArithmetic A) c) hd).2.1 t ht),
        fun r P hl hP => (langSilvermanConjectureIffRoot_3 (langSilvermanConjectureArithmetic A) _).1 ((h K (langSilvermanConjectureArithmetic A) m (langSilvermanConjectureCanonical (A := langSilvermanConjectureArithmetic A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (langSilvermanConjectureIffRoot_3 A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (langSilvermanConjectureIffRoot_3 A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (langSilvermanConjectureIffRoot_3 A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

set_option maxHeartbeats 1000000 in
theorem langSilvermanConjectureIffRoot : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ _root_.CanonicalHeights.Poly.HeightGap :=
  ⟨fun h K _ A m c => h K (langSilvermanConjectureArithmetic A) m (langSilvermanConjectureCanonical (A := langSilvermanConjectureArithmetic A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @PolyTheory.langSilverman) ∧ (type_of% @PolyTheory.overGround) ∧ (type_of% @PolyTheory.heightGap)) :=
  and_congr langSilvermanConjectureIffRoot_2 (and_congr langSilvermanConjectureIffRoot_5 langSilvermanConjectureIffRoot)

theorem theoremProved : LangSilvermanConjecture.Statement :=
  iff.2 ⟨PolyTheory.langSilverman, PolyTheory.overGround, PolyTheory.heightGap⟩

end LangSilvermanConjectureProof
end
