import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G18_Maps

namespace CampCite.CTR13.Proofs.G18Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def u (s : String)
    (h1 : isCleanChars s.toList = true := by decide)
    (h2 : endsWithDotChars s.toList = false := by decide)
    (h3 : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  NormalizedUrl.mkUrl s h1 h2 h3

private def mkOrg (name : String) (h : isCleanChars name.toList = true := by decide) : Contributor :=
  .organisation { name := c name h }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG18_1 : CTRRecord :=
  { id := c "g18_1_survey"
    ctrSection := .g18 .g18_1
    creators := [mkOrg "Example Mapping Agency"]
    date := .published { year := 2019 }
    title := { tokens := [.properNoun (c "Alder"), .properNoun (c "Valley"), .plainWord (c "ridge")] }
    identifier := some (c "sheet 42")
    description := some (c "1:50,000")
    publisher := some (c "Example Mapping Agency")
    series := some (c "Pathfinder series") }

theorem g18_1_survey_map_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G18.format true .g18_1 recG18_1 none)) =
      [ (.plain, ch ["Example Mapping Agency (2019) "]),
        (.italic, ch ["Alder Valley ridge"]),
        (.plain, ch [", sheet 42, 1:50,000. Example Mapping Agency (Pathfinder series)."]) ] := rfl

private def recG18_2 : CTRRecord :=
  { id := c "g18_2_online"
    ctrSection := .g18 .g18_2
    creators := [mkOrg "Example Web Cartography"]
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "Beacon"), .properNoun (c "Cove")] }
    identifier := some (c "Tile ab12cd")
    description := some (c "1:10,000")
    url := some (u "https://example.org/maps/ab12cd")
    accessedDate := some { year := 2025, month := some 7, day := some 5 } }

theorem g18_2_online_map_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G18.format true .g18_2 recG18_2 none)) =
      [ (.plain, ch ["Example Web Cartography (2024) "]),
        (.italic, ch ["Beacon Cove"]),
        (.plain, ch [", Tile ab12cd, 1:10,000. Available at: https://example.org/maps/ab12cd (Accessed: 5 July 2025)."]) ] := rfl

private def recG18_3 : CTRRecord :=
  { id := c "g18_3_gis"
    ctrSection := .g18 .g18_3
    creators := [mkOrg "Regional Ecology Trust"]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Map"), .plainWord (c "of"), .plainWord (c "wetland"),
      .plainWord (c "buffers")] }
    description := some (c "Scale 1cm = 1km")
    containerTitle := some { text := c "Wetland buffer zone datafile" }
    medium := some (c "ExampleGIS Desktop")
    publisher := some (c "GeoSuite Corp") }

theorem g18_3_gis_map_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G18.format true .g18_3 recG18_3 none)) =
      [ (.plain, ch ["Regional Ecology Trust (2024) "]),
        (.italic, ch ["Map of wetland buffers"]),
        (.plain, ch [". Scale 1cm = 1km. "]),
        (.italic, ch ["Wetland buffer zone datafile"]),
        (.plain, ch [". Using: "]),
        (.italic, ch ["ExampleGIS Desktop"]),
        (.plain, ch [". GeoSuite Corp."]) ] := rfl

private def recG18_4 : CTRRecord :=
  { id := c "g18_4_lidar"
    ctrSection := .g18 .g18_4
    creators := [mkOrg "Coastal Survey Unit"]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "2m"), .acronym (c "LIDAR"), .plainWord (c "elevation"),
      .plainWord (c "grid")] }
    url := some (u "https://example.org/datasets/lidar-2m")
    accessedDate := some { year := 2025, month := some 6, day := some 21 } }

theorem g18_4_map_dataset_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G18.format true .g18_4 recG18_4 none)) =
      [ (.plain, ch ["Coastal Survey Unit (2024) "]),
        (.italic, ch ["2m LIDAR elevation grid"]),
        (.plain, ch [" [Dataset]. Available at: https://example.org/datasets/lidar-2m (Accessed: 21 June 2025)."]) ] := rfl

private def recG18_5 : CTRRecord :=
  { id := c "g18_5_atlas"
    ctrSection := .g18 .g18_5
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "The"), .plainWord (c "example"),
      .plainWord (c "world"), .plainWord (c "atlas")] }
    edition := some (c "4th edn")
    publisher := some (c "Meridian Books") }

theorem g18_5_atlas_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G18.format true .g18_5 recG18_5 none)) =
      [ (.italic, ch ["The example world atlas"]),
        (.plain, ch [" (2023) 4th edn. Meridian Books."]) ] := rfl

theorem g18_require_accessed_flags :
    (Sections.G18.requireAccessedForDoi .g18_1,
     Sections.G18.requireAccessedForDoi .g18_2,
     Sections.G18.requireAccessedForDoi .g18_3,
     Sections.G18.requireAccessedForDoi .g18_4,
     Sections.G18.requireAccessedForDoi .g18_5) = (false, true, false, true, false) := rfl

end CampCite.CTR13.Proofs.G18Examples
