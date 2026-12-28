import CampCite.Core
import CampCite.CTR13.Section

namespace CampCite.CTR13

open CampCite.Core

namespace FormatNormalize

abbrev optTrimNonBlank := Core.FormatNormalize.optTrimNonBlank
abbrev optTrimContainer := Core.FormatNormalize.optTrimContainer
abbrev isMissingText := Core.FormatNormalize.isMissingText
abbrev isMissingContainer := Core.FormatNormalize.isMissingContainer
abbrev normalizeRole := Core.FormatNormalize.normalizeRole
abbrev normalizePerson := Core.FormatNormalize.normalizePerson
abbrev normalizeOrg := Core.FormatNormalize.normalizeOrg
abbrev normalizeContributor? := Core.FormatNormalize.normalizeContributor?
abbrev stripLeadingSingleDotClean := Core.FormatNormalize.stripLeadingSingleDotClean

/-- Normalize whitespace and blank optional text/container fields without dropping creators/editors. -/
def normalizeOptionalFields (r : CTRRecord) : CTRRecord :=
  { r with
    translatedTitle := optTrimNonBlank r.translatedTitle
    containerTitle := optTrimContainer r.containerTitle
    edition := optTrimNonBlank r.edition
    volume := optTrimNonBlank r.volume
    issue := optTrimNonBlank r.issue
    series := optTrimNonBlank r.series
    identifier := optTrimNonBlank r.identifier
    publisher := optTrimNonBlank r.publisher
    translator := optTrimNonBlank r.translator
    originalLanguage := optTrimNonBlank r.originalLanguage
    narrator := optTrimNonBlank r.narrator
    illustrator := optTrimNonBlank r.illustrator
    reprintNote := optTrimNonBlank r.reprintNote
    formatTag := optTrimNonBlank r.formatTag
    medium := optTrimNonBlank r.medium
    recipient := optTrimNonBlank r.recipient
    jurisdiction := optTrimNonBlank r.jurisdiction
    description := optTrimNonBlank r.description
    venue := optTrimNonBlank r.venue
    eventDate := optTrimNonBlank r.eventDate
    collectionName := optTrimNonBlank r.collectionName }

/-- Normalize whitespace and blank optional fields on a `CTRRecord` prior to reference formatting. -/
def normalizeRecord (r : CTRRecord) : CTRRecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap normalizeContributor?
    editors := r.editors.filterMap normalizeContributor? }

end FormatNormalize

end CampCite.CTR13
