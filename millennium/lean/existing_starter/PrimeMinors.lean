import Init

namespace Lantern

/-- Consecutive leading principal determinants. The off-diagonal is already scaled. -/
def nextMinor (last : Int × Int) (diagonal off : Int) : Int × Int :=
  (last.2, diagonal * last.2 - off * off * last.1)

def minor0 : Int × Int := (0, 1)
def minor1 := nextMinor minor0 (5 * (2^2 + 3^2) - 33) 0
def minor2 := nextMinor minor1 (5 * (3^2 + 5^2) - 33) (5 * 2 * 5)
def minor3 := nextMinor minor2 (5 * (5^2 + 7^2) - 33) (5 * 3 * 7)
def minor4 := nextMinor minor3 (5 * (7^2 + 11^2) - 33) (5 * 5 * 11)
def minor5 := nextMinor minor4 (5 * (11^2 + 13^2) - 33) (5 * 7 * 13)
def minor6 := nextMinor minor5 (5 * (17^2 - 3 * 13) - 33) (5 * 11 * 17)

theorem sixLeadingMinors :
    [minor1.2, minor2.2, minor3.2, minor4.2, minor5.2, minor6.2] =
    [32, 1884, 282108, 88004736, 66299302212, 3750310462404] := by
  decide

#print axioms sixLeadingMinors
end Lantern
