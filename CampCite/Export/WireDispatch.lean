import CampCite.Core
import CampCite.CTR13.Section
import CampCite.APA7.Section
import CampCite.HarvardAU.Section
import CampCite.IEEE.Section
import CampCite.Export.Json
import CampCite.Export.WireCore
import CampCite.Export.WireCodec
import CampCite.Export.WireCodecAPA7
import CampCite.Export.WireCodecHarvardAU
import CampCite.Export.WireCodecIEEE

namespace CampCite.Export

open CampCite.Core
open CampCite.CTR13
open CampCite.APA7
open CampCite.HarvardAU
open CampCite.IEEE
open CampCite.Export.WireCore

inductive StyleRequest where
  | ctr13 (doc : CitationDocument)
  | apa7 (doc : APADocument)
  | harvardAU (doc : HarvardAUDocument)
  | ieee (doc : IEEEDocument)
  deriving DecidableEq, Repr

def decodeStyleRequestVal (v : JsonVal) : Except WireError StyleRequest := do
  let kvs ← reqObj "document" v
  match objField? kvs "style" with
  | none | some .jnull | some (.jstr "harvard_ctr") =>
    .ctr13 <$> decodeDocumentVal v
  | some (.jstr "apa7") =>
    .apa7 <$> decodeAPADocumentVal v
  | some (.jstr "harvard_au") =>
    .harvardAU <$> decodeHarvardAUDocumentVal v
  | some (.jstr "ieee") =>
    .ieee <$> decodeIEEEDocumentVal v
  | some (.jstr s) =>
    .error (.invalidValue "style" s)
  | some _ =>
    .error (.invalidValue "style" "expected string")

def decodeStyleRequestJson (b : JsonBounds) (raw : String) : Except WireError StyleRequest := do
  let jv ← parseJson b raw
  decodeStyleRequestVal jv

end CampCite.Export
