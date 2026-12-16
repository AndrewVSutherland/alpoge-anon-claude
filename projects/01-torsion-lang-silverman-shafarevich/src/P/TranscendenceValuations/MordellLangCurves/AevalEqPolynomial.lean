import P.TranscendenceValuations.CurvePlaces.Place
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit

def aevalEqPolynomial {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K] (D : ι → Derivation R K K) (l : List ι) (g : K) : K :=
  l.foldr (fun i x => D i x) g

end ValuationHeightToolkit
